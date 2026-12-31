module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Bins
public import OAI.NumberTheory.Langlands.LatticeModifications.RelPic
import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Rule.Door
import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.RelPicExt

/-!
# Relative determinant is additive on block-diagonal packings

Resolve on one bin at a time. A step there induces a step on the
packed lattice by the same quotient rule.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y}

namespace GhostSystem.Lat

public lemma Rule.down_kernel {m : ℕ} {s : GhostSystem p G m} [PerfectRing k p]
    [PerfectLocal p X] [PerfectLocal p G.arr] {L M : s.Lat} (h : M ≤ L)
    {E : EQC G} {r : ℕ} (f : L.Rule E) (rank : E.val.HasRank r)
    (surj : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), Function.Surjective (f.app x))
    (ker : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (v : (L.atPt x).sub),
      v.val ∈ (M.atPt x).sub ↔ f.app x v = 0) :
    L.Down r M := by
  obtain ⟨M', d, eq⟩ := f.exists_door (fun _ _ => surj) rank
  have : M = M' := by
    apply le_antisymm <;> intro A _ x v hv
    · exact (eq _ x ⟨_, h x hv⟩).mpr ((ker _ _).mp hv)
    · exact (ker x ⟨_, d.le x hv⟩).mpr ((eq _ _ _).mp hv)
  exact this.symm ▸ d

end GhostSystem.Lat

namespace Lat.Bins

variable {I : Type} {n : I → ℕ} {m : ℕ} (r : Bins n m)
  (s : ∀ i, GhostSystem p G (n i)) (t : GhostSystem p G m)

public structure Streams : Prop where
  comm {A : CommAlgCat.{0} k} [PerfectRing A p] (g : G.arr A) (v : Vec p m A) (i : I) :
    r.chop (MatUnit.aut (t.mat g) v) i = MatUnit.aut ((s i).mat g) (r.chop v i)

namespace Streams

variable {r s t} (h : r.Streams s t)

public lemma pull {f : Y ⟶ X} (u : H.Map G f) (h : r.Streams s t) :
    r.Streams (fun i => (s i).pull u) (t.pull u) :=
  ⟨fun _ => h.comm _⟩

variable [Fintype I] (L : ∀ i, (s i).Lat)

@[expose] public def pack : t.Lat where
  atPt x := r.fill (fun i => (L i).atPt x)
  map _ _ := by simp only [map_fill, GhostSystem.Lat.map]
  act g := by
    rw [gauge_fill _ _ _ _ (h.comm g)]
    simp only [GhostSystem.Lat.act]

variable {L} {M : ∀ i, (s i).Lat}

public lemma pull_pack {f : Y ⟶ X} (u : H.Map G f) :
    (h.pack L).pull u = (h.pull u).pack (fun i => (L i).pull u) := rfl

public lemma near (w : ∀ i, (L i).Near (M i)) : (h.pack L).Near (h.pack M) := by
  choose d hd using w
  exact ⟨Finset.univ.sup d, fun _ _ x => r.within_fill fun i =>
    (hd i x).mono (Finset.le_sup (Finset.mem_univ _))⟩

variable (L) (i : I) {A : CommAlgCat.{0} k} [PerfectRing A p]

private def proj (x : X A) :
    ((h.pack L).atPt x).sub →ₗ[WittVector p A] ((L i).atPt x).sub :=
  (LinearMap.proj i).comp (r.split _).toLinearMap

private lemma surj_proj (x : X A) : Function.Surjective (proj h L i x) := by
  classical
  intro v
  obtain ⟨w, hw⟩ := (r.split (fun j => (L j).atPt x)).surjective (Pi.single i v)
  exact ⟨w, (congrFun hw i).trans (Pi.single_eq_same ..)⟩

private lemma val_proj (x : X A) (v) :
    (proj h L i x v).val = r.chop v.val i := rfl

private def rule {E : EQC G} (f : (L i).Rule E) : (h.pack L).Rule E where
  app x := (f.app x).comp (proj h L i x)
  map φ e _ := f.map φ e _
  act e _ := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, f.act]
    exact congrArg _ (Subtype.ext (by
      simp only [val_proj, GhostSystem.Lat.changeBasis_val, h.comm]))

variable {L i} [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

public lemma down {a : ℕ} (d : (L i).Down a (M i)) (eq : ∀ j, j ≠ i → L j = M j) :
    ∃ d' : (h.pack L).Down a (h.pack M),
      Nonempty ((h.pack L).quot _ d'.le ≅ (L i).quot _ d.le) := by
  have le : h.pack M ≤ h.pack L := by
    intro A _ x
    refine r.fill_mono fun j => ?_
    by_cases e : j = i
    · exact e ▸ d.le x
    · rw [eq _ e]
  let f := rule h L i ((L i).projRule _ d.le)
  have surj {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
      Function.Surjective (f.app x) :=
    ((L i).surj_proj _ _ _).comp (surj_proj h L i x)
  have ker {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A)
      (v : ((h.pack L).atPt x).sub) :
      v.val ∈ ((h.pack M).atPt x).sub ↔ f.app x v = 0 := by
    refine Iff.trans ?_ (d.proj_eq_zero x (proj h L i x v)).symm
    refine ⟨fun hv => hv i, fun hv j => ?_⟩
    by_cases e : j = i
    · subst j; exact hv
    · beta_reduce
      rw [← eq _ e]
      exact v.property j
  have d' := f.down_kernel le d.hasRank surj ker
  exact ⟨d', d'.iso_of_rule d.hasRank f (fun x v => (ker x v).mp) surj⟩

variable [RelPicAPI p k]

private lemma walk (w : (L i).UnitWalk (M i)) (eq : ∀ j, j ≠ i → L j = M j) :
    (h.pack L).relPic (h.pack M) = (L i).relPic (M i) := by
  classical
  let F := Function.update L i
  have self x : F x i = x := Function.update_self ..
  have other {x y j} (e : j ≠ i) : F x j = F y j := by simp [F, e]
  have left : F (L i) = L := Function.update_eq_self ..
  have right : F (M i) = M := funext fun j => by
    by_cases e : j = i
    · subst j; exact self _
    · rw [← eq _ e]; unfold F; rw [Function.update_of_ne e]
  conv_lhs => rw [← left, ← right]
  refine w.relPic_eq (fun x => h.pack (F x)) ?_ ?_
  · intro x y d
    refine h.near fun j => ?_
    by_cases e : j = i
    · subst j; rwa [self, self]
    · rw [other (y := y) e]
  · intro x y d
    have dx : (F x i).Down 1 (F y i) := by rwa [self, self]
    obtain ⟨d', ⟨u⟩⟩ := h.down dx fun _ => other
    rw [d'.relPic_congr dx u, self, self]

public lemma step (d : ∀ j, (L j).Near (M j)) (eq : ∀ j, j ≠ i → L j = M j) :
    (h.pack L).relPic (h.pack M) = (L i).relPic (M i) := by
  refine RelPicAPI.resolve (d i) fun u w => ?_
  rw [(h.near d).pull_relPic, (d i).pull_relPic, pull_pack, pull_pack]
  exact (h.pull u).walk w fun j e => by rw [eq j e]

public lemma relPic (d : ∀ j, (L j).Near (M j)) :
    (h.pack L).relPic (h.pack M) = ∑ j, (L j).relPic (M j) := by
  classical
  let F (s : Finset I) := fun j => if j ∈ s then L j else M j
  have near s j : (F s j).Near (M j) := by unfold F; split; exact d _; rfl
  suffices ∀ s, (h.pack (F s)).relPic (h.pack M) = ∑ j ∈ s, (L j).relPic (M j) by
    simpa [F] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [F, GhostSystem.Lat.relPic_self]
  | @insert i s hi ih =>
    have e : ∀ j, j ≠ i → F (insert i s) j = F s j := fun j hj => by simp [F, hj]
    have w j : (F (insert i s) j).Near (F s j) :=
      (near _ j).trans (near _ j).symm
    rw [← (h.near w).relPic_add (h.near (near _)), h.step w e, ih, Finset.sum_insert hi]
    simp [F, hi]

end Streams
end Lat.Bins
end OAI.NumberTheory.Langlands.LatticeModifications
