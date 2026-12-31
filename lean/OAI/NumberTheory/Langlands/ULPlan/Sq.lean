module

public import OAI.NumberTheory.Langlands.ULPlan.Sub
public import OAI.NumberTheory.Langlands.Sq.SqSquare

/-!
# Subquotient relations in the measured ultralimit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]
variable (X Y : P.cat) (q : ∀ i, Sq (X.rep i) (Y.rep i))

omit [Serre.Available] in
private theorem pull_aux {D : Ac} [Abel D] {A B : D} (r : Sq A B) :
    bip.inr.pull r.rel = ⊥ := by
  apply le_bot_iff.mp
  intro y hy
  simp only [Mor.mem_pull, Sq.mem_rel] at hy
  have h : r.has 0 y := by simpa using hy
  simpa using r.uniq h r.has_zero

omit [Serre.Available] in
private theorem push_aux {D : Ac} [Abel D] {A B : D} (r : Sq A B) :
    bip.snd.push r.rel = ⊤ := by
  apply top_le_iff.mp
  intro y _
  obtain ⟨x,h⟩ := r.exists_has y
  exact ⟨_, h, bip.snd_pair x y⟩

/-- Pass a sequence of subquotient relations to the limit. -/
def sq : Sq X Y where
  rel := P.sub (bip X Y) fun i => (q i).rel
  single := by
    let r := P.sub (bip X Y) fun i => (q i).rel
    have hp : bip.inr.pull r = ⊥ := by
      dsimp only [r]
      rw [← P.map_inr X Y, ← sub_pull]
      rw [← P.sub_bot]
      exact P.sub_congr Y (fun i => pull_aux (q i))
    intro x y z hy hz
    have h : y - z ∈ bip.inr.pull r := by
      rw [Mor.mem_pull]
      have e : bip.inr.act (y - z) = bip.pair x y - bip.pair x z := by
        apply bip.el_ext <;> simp
      exact e.symm ▸ r.sub_mem hy hz
    simpa [hp, sub_eq_zero] using h
  onto y := by
    let r := P.sub (bip X Y) fun i => (q i).rel
    have h : bip.snd.push r = ⊤ := by
      dsimp only [r]
      rw [← P.map_snd X Y, ← sub_push]
      rw [← P.sub_top]
      exact P.sub_congr Y (fun i => push_aux (q i))
    have : y ∈ bip.snd.push r := by rw [h]; trivial
    obtain ⟨z,hz,rfl⟩ := this
    exact ⟨_, (bip.pair_eta z).symm ▸ hz⟩

theorem sq_rel : (P.sq X Y q).rel = P.sub (bip X Y) (fun i => (q i).rel) := rfl

theorem sq_pull (s : ∀ i, Sb (Y.rep i)) :
    (P.sq X Y q).pull (P.sub Y s) = P.sub X fun i => (q i).pull (s i) := by
  rw [Sq.pull, sq_rel, ← P.map_snd X Y, ← P.map_fst X Y, ← sub_pull, ← sub_inf, ← sub_push]
  rfl

theorem sq_push (s : ∀ i, Sb (X.rep i)) :
    (P.sq X Y q).push (P.sub X s) = P.sub Y fun i => (q i).push (s i) := by
  rw [Sq.push, sq_rel, ← P.map_snd X Y, ← P.map_fst X Y, ← sub_pull, ← sub_inf, ← sub_push]
  rfl

theorem sq_lo : (P.sq X Y q).lo = P.sub X fun i => (q i).lo := by
  rw [Sq.lo, ← P.sub_bot, sq_pull]
  rfl

theorem sq_hi : (P.sq X Y q).hi = P.sub X fun i => (q i).hi := by
  rw [Sq.hi, ← P.sub_top, sq_pull]
  rfl

theorem sq_square (X' Y' : P.cat) (q' : ∀ i, Sq (X'.rep i) (Y'.rep i))
    (f : ∀ i, Mor (X.rep i) (X'.rep i)) (g : ∀ i, Mor (Y.rep i) (Y'.rep i))
    (h : ∀ i, (q i).Square (q' i) (f i) (g i)) :
    (P.sq X Y q).Square (P.sq X' Y' q') (P.map X X' f) (P.map Y Y' g) := by
  rw [Sq.square_iff, sq_rel, sq_rel, ← P.map_bip_map, ← sub_push]
  apply P.sub_mono
  exact fun i => (Sq.square_iff ..).mp (h i)


omit [Serre.Available] in
private theorem ext_aux {D : Ac} [Abel D] {A B : D} {r s : Sq A B}
    (h : r.rel = s.rel) : r = s :=
  Sq.ext fun _ _ => by rw [Sq.has, Sq.has, h]

theorem sq_refl :
    P.sq X X (fun i => Sq.refl (X.rep i)) = Sq.refl X := by
  apply ext_aux
  change P.sub (bip X X) (fun i => (aid (X.rep i)).graph) = (aid X).graph
  rw [← P.map_aid X, ← sub_graph]

theorem sq_prod (X' Y' : P.cat) (q' : ∀ i, Sq (X'.rep i) (Y'.rep i)) :
    P.sq (bip X X') (bip Y Y') (fun i => (q i).prod (q' i)) =
      (P.sq X Y q).prod (P.sq X' Y' q') := by
  apply ext_aux
  rw [sq_rel, Sq.prod]
  change _ = (bip.map bip.fst bip.fst).pull _ ⊓ (bip.map bip.snd bip.snd).pull _
  rw [sq_rel, sq_rel, ← P.map_fst X X', ← P.map_fst Y Y', ← P.map_snd X X', ← P.map_snd Y Y',
    ← map_bip_map, ← map_bip_map, ← sub_pull, ← sub_pull, ← sub_inf]
  rfl

theorem sq_seq (Z : P.cat) (r : ∀ i, Sq (Y.rep i) (Z.rep i)) :
    P.sq X Z (fun i => (q i).seq (r i)) = (P.sq X Y q).seq (P.sq Y Z r) := by
  apply ext_aux
  change _ = ((P.sq X Y q).prod (Sq.refl Z)).pull _
  rw [sq_rel, sq_rel, ← P.sq_refl Z, ← sq_prod, sq_pull]
  rfl

end OAI.NumberTheory.Langlands.ULPlan
