module

public import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Certificate
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Marking
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Sheen
public import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Muslin

import OAI.NumberTheory.Langlands.AG.Affine

import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure

/-!
# Pure N; expression in auxiliary hyperplanes only
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word} {ι : Type}
  (idx : P.Panel ≃ ι)

open Rialto

section
variable {k l : Type} [CommRing k] [CommRing l] {z : P.Marker a k}

lemma yoke_bc (σ : k →+* l) (z : P.Marker a k) (j) :
    Pic.baseChange σ (yoke z j).cls = (yoke (z.baseChange σ) j).cls := by
  unfold yoke
  rw [← Pic.pull_cls, Pic.baseChange_pull, Pic.baseChange_cls, P.castLine_bc]
  rfl

lemma Staple.bc (h : Staple z) (σ : k →+* l) : Staple (z.baseChange σ) where
  closed := h.closed.baseChange σ
  span i := by
    rw [← yoke_bc]
    refine PicGenerated.maps (Pic.baseChange σ) ?_ (h.span i)
    intro j
    rw [Function.comp_apply,yoke_bc]
    exact PicGenerated.line j

variable {I J : Type} [Fintype I] [Fintype J] {r : Roster P I J} {g : Parade a k}

open Room

set_option backward.isDefEq.respectTransparency.types false in
lemma staple_marking [CourtAPI] (m : Marking r g) (pos : 0 < dim r.rear) :
    Staple (m.marker pos) where
  closed := by
    change ClosedImm (prod.map m.pin (𝟙 _) ≫ (r.split k).inv)
    refine ClosedImm.comp ?_ (.of_isIso _)
    exact BaseStable.base (P := ClosedImm) (a := prod.fst) (g := prod.fst) m.closed
      (.flip (.of_right (prod.isPullback ..).flip rfl (prod.isPullback ..).flip))
  span := by
    intro i
    cases i with
    | inr j => exact PicGenerated.line j
    | inl j =>
      let line := a.ruff k j
      let T := (if (P.word.get j).down then line.dual else line).pull g.map
      let X := row r.rear k
      change PicGenerated _ (Pic.pull (prod.fst (Y := X)) T.cls)
      refine PicGenerated.maps _ ?_ ((full_gen _).mp m.full _)
      intro i
      convert PicGenerated.line (r.front i) using 1
      change Pic.pull (prod.map m.pin (𝟙 _) ≫ prod.fst) (tile r.front k i).cls = _
      rw [← m.graph_strip]
      rfl

end

open MvPolynomial

section
variable {τ : Type} {R : Type*} [CommRing R] [Algebra ℚ R]

def fork [Fintype τ] (c : ι → τ → ℚ) (i : ι) : MvPolynomial (Option τ) ℚ :=
  ∑ j, C (c i j) * X (some j)

lemma fork_eval [Fintype τ] (p : Regalia ι) (f : τ → ι)
    (y y' : ι → R) (d : R) (c : ι → τ → ℚ) (h : ∀ i, ∑ j, c i j • y (f j) = y' i) :
    Regalia.normal ⟨rename (Option.map f) (p.normal (fork c) (X none))⟩ y d = p.normal y' d := by
  let v : Option ι → R := fun | some i => y i | none => d
  let F := ((aeval v).comp (rename (Option.map f))).toRingHom (R := ℚ)
  change F (p.normal _ _) = _
  rw [p.map_normal, show F (X none) = d from by simp [F,v]]
  congr 1
  funext i
  simpa [F,fork,v,Algebra.smul_def] using h i

/-- Matrix substitution expression through the smaller type. -/
lemma pure_poly [Fintype τ] {p : Regalia ι} {m : ℕ} (hom : p.Homog m) (mon : p.Monic m)
    (f : τ → ι) (y y' : ι → R) (d : R)
    (c : ι → τ → ℚ) (h : ∀ i, ∑ j, c i j • y (f j) = y' i) :
    ∃ q : Regalia ι, q.Homog m ∧ q.Monic m ∧ q.normal y d = p.normal y' d ∧
      ∃ q' : Regalia τ, q.poly = rename (Option.map f) q'.poly := by
  let sub := fork c
  let q' : Regalia τ := ⟨p.normal sub (X none)⟩
  let q : Regalia ι := ⟨rename (Option.map f) q'.poly⟩
  refine ⟨q,?_,?_,?_,q',rfl⟩
  · exact (hom.homogeneous_normal sub (fun _ =>
      .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X ..) _ (isHomogeneous_X ..)).rename_isHomogeneous
  · exact (fork_eval p f 0 0 _ c (by simp)).trans mon
  · exact fork_eval p f y y' d c h

end

lemma weave {k τ : Type} [CommRing k] {C : Space k} [Fintype τ]
    (l : Pic C) (L : τ → QC.Line C) (s : PicGenerated L l)
    {R : Type*} [AddCommGroup R] [Module ℚ R] (f : Pic C →+ R) :
    ∃ c : τ → ℚ, ∑ i, c i • f (L i).cls = f l := by
  refine (Submodule.mem_span_range_iff_exists_fun ℚ (v := fun i => f (L i).cls)).mp ?_
  induction s with
  | line p =>
    exact Submodule.subset_span ⟨p,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | root k hk _ ih =>
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ] at ih
    exact (Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ) |>.mpr hk)).mp ih

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {z : P.Marker a k} {idx} {p q : Regalia ι}

lemma pure_cert [ChernAPI k] {τ : Type} [Fintype τ] (u : τ → P.Panel)
    (D : P.Panel → Pic z.C)
    (gen : ∀ i, PicGenerated (yoke z ∘ u) (D i))
    (hp : Fits z idx p)
    (eq : ClosedImm (pin z) →
      p.normal (fun i => PowerSeries.C (sheen (D (idx.symm i))) * PowerSeries.X) (-1) =
        shuttle z idx p) :
    ∃ q, Fits z idx q ∧ Tiny (idx ∘ u) q := by
  let f : Pic z.C →+ PowerSeries (A z.C) :=
    (AddMonoidHom.mulRight PowerSeries.X).comp (PowerSeries.C.toAddMonoidHom.comp sheen)
  let y i := f (yoke z (idx.symm i)).cls
  choose v e using fun i => weave _ _ (gen (idx.symm i)) f
  obtain ⟨q,qh,qm,r,s⟩ := pure_poly hp.1 hp.2.1 (idx ∘ u) y (f ∘ D ∘ idx.symm) (-1) v
    (fun i => by simp [y]; exact e i)
  refine ⟨q,⟨qh,qm,fun hc => ?_⟩,s⟩
  rw [show shuttle z idx q = _ from r.trans (eq hc)]
  exact hp.2.2 hc

end OAI.NumberTheory.Langlands.LatticeModifications.Linen

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open PowerSeries Finset

variable {ι : Type} {R : Type*} [CommRing R] [Algebra ℚ R]
    {p q : Regalia ι} {r : ℕ}

lemma thread_coeff (h : p.Homog r) (y : ι → R) {i : ℕ} (hi : i ≤ r) :
    coeff i ((-1)^r * p.normal (fun i => C (y i) * X) (-1)) =
     thread p r y i * (-1)^(r-i) := by
  rw [thread_eq h,map_sum]
  have key (a : R) (j k : ℕ) : C a * (X^j * (-1)^k) = C (a * (-1)^k) * X^j := by
    rw [map_mul,map_pow,map_neg,map_one]
    ac_rfl
  simp only [key, coeff_C_mul_X_pow]
  simp [show i < r+1 by omega]

lemma train_eq {S : Type*} [CommRing S] [Algebra ℚ S]
    (hp : p.Homog r) (hq : q.Homog r) (y : ι → R)
    (e : p.normal (fun i => C (y i) * X) (-1) = q.normal (fun i => C (y i) * X) (-1))
    (f : R →+* S) (d : S) :
    p.normal (f ∘ y) d = q.normal (f ∘ y) d := by
  apply (isUnit_one.neg.pow r).mul_right_inj.mp
  rw [show f ∘ y = (fun i => f (y i) * 1) by ext; rw [mul_one]; rfl,
    thread_eq hp,thread_eq hq]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have g := thread_coeff hp y (i := i) (by omega)
  rw [e,thread_coeff hq y (by omega)] at g
  rw [((isUnit_one.neg.pow _).mul_left_inj).mp g]

open AG Space

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
    {idx : P.Panel ≃ ι}
    {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    {z : P.Marker a k}

lemma Certificate.train (cp : Certificate z idx p) (cq : Certificate z idx q)
    (hp : p.Homog z.m) (hq : q.Homog z.m)
    (cl : ClosedImm (pin z)) :
    p.normal (Polynomial.C ∘ width z idx) Polynomial.X =
      q.normal (Polynomial.C ∘ width z idx) Polynomial.X := by
  obtain ⟨s⟩ := (cp cl).1
  exact train_eq hp hq _ (((cp cl).2 s).trans ((cq cl).2 s).symm) ..

lemma Fits.exhibit [ChernAPI k] (h : Fits z idx p) : Exhibit z idx p (width z idx) where
  fits := h
  train cl _ fits' := Certificate.train h.2.2 fits'.2.2 h.1 fits'.1 cl
  pure_exists hs := pure_cert Sum.inr (fun i => (yoke z i).cls) hs.span h (fun _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Linen

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory Rialto

/-- BS issuance (upsert to Marking.has_marker). -/
theorem has_marker {k : Type} [CommRing k] {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
    {I J : Type} [Fintype I] [Fintype J] {r : Roster P I J} {g : Parade a k}
    (m : Marking r g) (pos : 0 < Room.dim r.rear) :
    ∃ z : P.Marker a k,
      (⟨z.C, z.ι⟩ : Σ C, C ⟶ P.castSpace a k) = ⟨_, m.graph⟩ ∧ Staple z := by
  have := CourtAPI.proved
  exact ⟨m.marker pos, rfl, staple_marking m pos⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Linen
