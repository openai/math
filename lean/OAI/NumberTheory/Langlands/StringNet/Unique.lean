module

public import OAI.NumberTheory.Langlands.StringNet.StringCore
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.Ctx.SplitMore
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Uniqueness of execution paths

* `Path.swap`: exchange consecutive gates `g`, `h` if the input labels of `h` do
  not overlap the output labels of `g`.
* `Path.expose_gate`: thus promote a gate to the front if its input labels are
  disjoint from *all* gate outputs.
* `Path.unique`: two paths with same gate multiset and fresh outputs denote the same
  arrow. By induction on the first path, exposing its head gate in the second.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.StringNet

open scoped Ac
open Ctx Ctx.Iso

variable {C : Ac} {X Y Z W : State C}

private theorem Apart.left (h : Apart X Y) (e : Emb Z X) : Apart Z Y :=
  fun i j hij => h (e i) j ((e.lab i).trans hij)

private theorem Apart.symm (h : Apart X Y) : Apart Y X :=
  fun i j => Ne.symm (h j i)

private theorem Distinct.pre (h : Distinct X) (e : Emb Y X) : Distinct Y := by
  intro i j hij
  apply e.injective
  apply h
  rw [e.lab, e.lab]
  exact hij

private theorem Distinct.uniq (h : Distinct X) (e d : Iso X Y) : e = d :=
  Iso.ext fun i => h.pre e.symm.emb ((e.lab i).trans (d.lab i).symm)

public theorem Distinct.pair (h : Distinct X) (k : Distinct Y) (a : Apart X Y) :
    Distinct (X.pair Y) := by
  rintro (i | i) (j | j) hij
  · exact congrArg Sum.inl (h hij)
  · exact (a i j hij).elim
  · exact (a j i hij.symm).elim
  · exact congrArg Sum.inr (k hij)

private theorem Apart.pair (h : Apart X Z) (k : Apart Y Z) : Apart (X.pair Y) Z := by
  rintro (i | i) j
  · exact h i j
  · exact k i j

private def flip (X Y Z : State C) :
    Iso (X.pair (Y.pair Z)) (Y.pair (X.pair Z)) :=
  (assoc ..).symm.trans (((braid ..).pair (.refl Z)).trans (.assoc ..))

/-- Factorization of a rearrangement avoiding one block. -/
private theorem factor (e : Iso (X.pair Y) (Z.pair W)) (a : Apart X Z) :
    ∃ (T : State C) (u : Iso Y (Z.pair T)) (v : Iso (X.pair T) W),
      e = ((Iso.refl X).pair u).trans
        ((flip X Z T).trans ((Iso.refl Z).pair v)) := by
  let j := (Emb.inl Z W).trans e.symm.emb
  have hd : (Emb.inl X Y).Disjoint j := by
    intro i k h
    apply a i k
    rw [← (Emb.inl X Y).lab i, h, j.lab]
  let i := j.factor (Emb.inr X Y) (Emb.sub_inr_of_disjoint hd)
  let s := i.split
  let d := ((Iso.refl X).pair s.iso.symm).trans (flip X Z s.rest)
  obtain ⟨v, hv⟩ := (d.symm.trans e).pair_of_inl (by
    intro k
    change e (Sum.inr (s.iso (.inl k))) = _
    have hi : Sum.inr (i k) = j k :=
      Emb.factor_apply j _ (Emb.sub_inr_of_disjoint hd) k
    rw [s.spec, hi]
    exact e.apply_symm_apply _)
  refine ⟨s.rest, s.iso.symm, v, ?_⟩
  change e = d.trans ((Iso.refl Z).pair v)
  rw [← hv, ← trans_assoc, trans_symm, refl_trans]

variable [Tensor C] {l m : List (Gate C)} {g h : Gate C}

private theorem Fresh.step (z : Fresh X (g :: l)) (e : Iso X (g.src.pair Y)) :
    Fresh (g.tgt.pair Y) l := by
  obtain ⟨d, p⟩ := List.pairwise_cons.mp z.pairwise
  let j := (Emb.inr g.src Y).trans e.symm.emb
  exact {
    start := (z.each g (by simp)).pair (z.start.pre j)
      ((z.separates g (by simp)).left j).symm
    each := fun h hh => z.each h (List.mem_cons_of_mem _ hh)
    separates := fun h hh => (d h hh).pair ((z.separates h (List.mem_cons_of_mem _ hh)).left j)
    pairwise := p }

private theorem flip_eq (X Y Z : State C) :
    move (flip X Y Z) =
      (tAssoc (val X) (val Y) (val Z)).inv ≫ₐ
        (tBraid _ _).hom ▷ₐ val Z ≫ₐ (tAssoc _ _ _).hom := by
  rw [flip, move_trans, move_trans, move_pair, move_refl]
  unfold move
  rw [coh_symm, coh_assoc, coh_braid, coh_assoc]; rfl

private theorem flip_nat (f : Mor (val X) (val Y)) (Z W : State C) :
    f ▷ₐ val (Z.pair W) ≫ₐ move (flip Y Z W) =
      move (flip X Z W) ≫ₐ val Z ◁ₐ (f ▷ₐ val W) := by
  rw [flip_eq, flip_eq]
  rw [← tMap_aid (val Z) (val W),
    raₐ% tAssoc_inv_nat, ← raₐ% wr_seq, tBraid_nat, raₐ% wr_seq, tAssoc_nat]
  simp only [Mor.seq_assoc]

private theorem flip_cancel (X Y Z : State C) :
    move (flip X Y Z) ≫ₐ move (flip Y X Z) = aid _ := by
  have e : (flip X Y Z).trans (flip Y X Z) = .refl _ :=
    Iso.ext (by rintro (_ | (_ | _)) <;> rfl)
  rw [← move_trans, e, move_refl]

private theorem exchange (f : Mor (val X) (val Y)) (k : Mor (val Z) (val W)) (T : State C) :
    f ▷ₐ val (Z.pair T) ≫ₐ move (flip Y Z T) ≫ₐ k ▷ₐ val (Y.pair T) =
      move (flip X Z T) ≫ₐ k ▷ₐ val (X.pair T) ≫ₐ move (flip W X T) ≫ₐ
        f ▷ₐ val (W.pair T) ≫ₐ move (flip Y W T) := by
  rw [raₐ% flip_nat (X := X), flip_nat (X := X), raₐ% flip_cancel, wl_seq_wr, wr_seq_wl]

private theorem slide (f : Mor (val X) (val Y)) (e : Iso Z W) :
    f ▷ₐ val Z ≫ₐ move ((Iso.refl Y).pair e) =
      move ((Iso.refl X).pair e) ≫ₐ f ▷ₐ val W := by
  rw [move_pair, move_refl, move_pair, move_refl, wr_seq_wl, wl_seq_wr]

namespace Path

variable {f k : Mor (val X) (val Y)}

private theorem swap (p : Path (g :: h :: l) X Y f) (a : Apart g.tgt h.src) :
    Path (h :: g :: l) X Y f := by
  cases p with
  | cons _ d q =>
    cases q with
    | cons _ e r =>
      obtain ⟨T, u, v, rfl⟩ := factor e a
      rw [move_trans, move_trans]
      simp only [Mor.seq_assoc]
      rw [raₐ% slide (X := g.src), ← raₐ% slide (Y := h.tgt) _ v,
        raₐ% exchange (X := g.src) (W := h.tgt)]
      have r₁ := (r.pull ((Iso.refl _).pair v)).pull (flip ..)
      have r₂ := cons h (flip ..) (cons g (flip ..) r₁)
      exact (r₂.pull ((Iso.refl _).pair u)).pull d

private theorem expose_gate (p : Path m X Y f) (mem : g ∈ m)
    (a : ∀ h ∈ m, Apart h.tgt g.src) :
    ∃ l, m.Perm (g :: l) ∧ Path (g :: l) X Y f := by
  induction p with
  | pure => cases mem
  | cons h e p ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .refl _, cons _ e p⟩
    · obtain ⟨l, s, q⟩ := ih mem (fun k hk => a k (List.mem_cons_of_mem _ hk))
      exact ⟨h :: l, (s.cons h).trans (.swap ..), (cons h e q).swap (a h (by simp))⟩

private theorem peel (p : Path (g :: l) X Y f) (e : Iso X (g.src.pair Z))
    (hx : Distinct X) :
    ∃ r, Path l (g.tgt.pair Z) Y r ∧ f = move e ≫ₐ g.run ▷ₐ val Z ≫ₐ r := by
  cases p with
  | cons _ d q =>
    obtain ⟨v, hv⟩ := (e.symm.trans d).pair_of_inl (by
      intro i
      apply hx.pre d.symm.emb
      rw [Iso.lab])
    refine ⟨_, q.pull ((Iso.refl g.tgt).pair v), ?_⟩
    rw [raₐ% slide (X := g.src), ← hv, ← raₐ% move_trans, ← trans_assoc,
      trans_symm, refl_trans]

/-- A diagram is determined by boundary and gate multiset, provided
wire labels are fresh at all production sites. -/
public theorem unique (p : Path l X Y f) (q : Path m X Y k)
    (s : l.Perm m) (z : Fresh X l) : f = k := by
  induction p generalizing m with
  | pure e =>
    have h : m = [] := List.perm_nil.mp s.symm
    subst m
    cases q with
    | pure d => rw [z.start.uniq e d]
  | @cons X R Y l g e _ _ ih =>
    let j := (Emb.inl g.src R).trans e.symm.emb
    obtain ⟨n, sn, r⟩ := q.expose_gate (g := g) (s.mem_iff.mp (by simp))
      (fun h hh => ((z.separates h (s.mem_iff.mpr hh)).left j).symm)
    obtain ⟨t, u, eq⟩ := r.peel e z.start
    rw [eq, ← ih u (s.trans sn).cons_inv (z.step e)]

end Path
end OAI.NumberTheory.Langlands.StringNet
