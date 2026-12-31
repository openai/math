module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlagWeave
public import OAI.NumberTheory.Langlands.WireSys.Junction.Matched

/-! Matching flags is stable under weaving. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.KitRep
open Lab

variable {K : LabelKit} {N : Ac.{0}} [Tensor N] (R : KitRep K N)
    {I : Type*} {S : WireSys N} [S.Complete] [S.Independent]
    {T : I → WireSys N} [∀ i, (T i).Complete] [∀ i, (T i).Independent]
    {g : S.Junction T} {U : UFrame I} (h : g.Valid U)
    {A B : Lab K} {a : S.Flag (R.wire A)} {x : ∀ i, (T i).Flag (R.wire A)}

include h

theorem matched_flags_unit :
    g.Matched U (R.flags S).unit (fun i => (R.flags (T i)).unit) := by
  simp only [flags_unit]
  exact .zero h (Filter.Eventually.of_forall fun _ => by rw [R.mass_unit, R.mass_unit])

theorem matched_flags_act (e : Gate A B) (ha : g.Matched U a x) :
    g.Matched U ((R.flags S).act e a) (fun i => (R.flags (T i)).act e (x i)) :=
  ha.trans h (R.gate e)

theorem matched_flags_mul (ha : g.Matched U a x) {b : S.Flag (R.wire B)}
    {y : ∀ i, (T i).Flag (R.wire B)} (hb : g.Matched U b y) :
    g.Matched U ((R.flags S).mul a b) (fun i => (R.flags (T i)).mul (x i) (y i)) :=
  (ha.tensor h hb).trans h (R.tensIso A B)

theorem matched_flags_weave {ι : Type*} [Fintype ι] {D : ι → Lab K} (p : Parts A D)
    {a : ∀ j, S.Flag (R.wire (D j))}
    {x : ∀ i j, (T i).Flag (R.wire (D j))}
    (ha : ∀ j, g.Matched U (a j) (fun i => x i j)) :
    g.Matched U ((R.flags S).weave p a) (fun i => (R.flags (T i)).weave p (x i)) := by
  suffices H : ∀ {s L f} (q : Weaver.Plan D s L f),
      g.Matched U ((R.flags S).run a q) (fun i => (R.flags (T i)).run (x i) q) from
    H (Weaver.plan p)
  intro s L f q
  induction q with
  | nil =>
    simp only [Weaver.run]
    exact R.matched_flags_unit h
  | cons j _ _ ih =>
    simp only [Weaver.run]
    exact R.matched_flags_mul h (ha j) ih
  | via e _ ih =>
    simp only [Weaver.run]
    exact R.matched_flags_act h e ih

end OAI.NumberTheory.Langlands.LatticeModifications.KitRep
