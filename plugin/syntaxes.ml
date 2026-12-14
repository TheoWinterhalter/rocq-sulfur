
(** Rocq summary listing all generated syntaxes *)
open Prelude
open Signature

type t = signature * ops_all

let syntaxes : t list ref =
  Summary.ref ~name:"sulfur_syntaxes" []

let add_syntax : t -> Libobject.obj =
  Libobject.declare_object {
    (Libobject.default_object "sulfur_syntaxes") with
    cache_function = (fun s -> syntaxes := s :: !syntaxes) ;
    load_function = (fun _ s -> syntaxes := s :: !syntaxes) ;
    classify_function = (fun _ -> Keep)
  }

let all () =
  !syntaxes

let of_term env sigma t =
  let ty = Reductionops.whd_all env sigma (Retyping.get_type_of env sigma t) in
  let ty = match EConstr.kind sigma ty with Prod (_, _, c) -> c | _ -> ty in
  let is_syntax (_, ops) =
    match EConstr.kind sigma ty with
    | Ind (i, _) -> Environ.QInd.equal env ops.ops_conc.term i
    | _ -> false
  in
  match List.find_opt is_syntax !syntaxes with
  | Some s -> s
  | None ->
    Log.error "Sulfur: not a term or a substitution of a generated syntax."
