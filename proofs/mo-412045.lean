import OMAStatements.S_mo_412045

open OMA.S_mo_412045

theorem OMA.solution : type_of% @OMA.S_mo_412045.main := by
  intro a b c d ha hc n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', ih x]
    unfold affcomm
    push_cast
    field_simp
    ring
