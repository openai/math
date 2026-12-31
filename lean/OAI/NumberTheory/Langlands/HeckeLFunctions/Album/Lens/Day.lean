module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Shine

/-!
# Local graph theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Lens

open LinearAlgebra.Langlands

open Harmonic CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k]
variable {G : Ground} {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}
  {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}

variable [G.DivPull] [HaveOmega k]

open CompactlySupported

variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}

open Schatten

variable (L : A.Lens) (p : A.Plays d₀ d)

abbrev small : Cutoff := ⟨2,le_rfl⟩

/-- Local realization on the model ring. -/
def day (P) : (H.R P.n).signed.Hom (L.ring P) :=
  (L.shine small P).comp (p.play P small)

lemma shine_play (N x) :
    L.shine N P (p.play P N x) = L.day p P x := by
  rw [← L.shine_drop N (show small ≤ N from N.prop), (p.prepared P).drop_play]
  rfl

lemma travel_day (f : P ⟶ Q) (x) :
    L.travel f (L.day p Q x) = L.day p P (H.pullR f.sub x) := by
  rw [← L.shine_play p small, ← L.shine_move,p.move_play,L.shine_play]

include p in
lemma travel_c₁ (f : P ⟶ Q) (x) :
    L.travel f (L.c₁ Q x) = L.c₁ P (Complexif.map (G.divPull f) x) := by
  rw [← L.shine_c₁ small p.toPowers,← L.shine_c₁ small p.toPowers,← L.shine_move]
  exact congrArg _ (A.moveH_c₁ _ f _ _ x)

/-- Local W is the image of W by comparison. -/
def image (P) (i : ℤ) : Submodule ℂ (RingH (A.D P).J (L.band.V P)) :=
  ((H.R P.n).signed.piece i).map (L.day p P).toLinearMap

variable [SplitResult]

lemma diagonal_day (x) : L.day p P x ∈ L.diagonal P :=
  L.shine_diag small (((p.recital P).realizes _).diagonal x)

lemma inj_day {i} (hi : i ≤ 2) :
    Set.InjOn (L.day p P) ((H.R P.n).signed.piece i) := by
  let r := (p.recital P).realizes small
  intro x hx y hy e
  exact r.injective (L.inj_top small p.toPowers (p.whole P) hi
    ((r.top i _).mpr ⟨x,hx,rfl⟩) ((r.top i _).mpr ⟨y,hy,rfl⟩) e)

lemma day_high {i} {x} (hi : 2 < i) (hx : (H.R P.n).gr.Homog i x) :
    L.day p P x = 0 :=
  (L.lamp.b P).zero_high hi (L.diagonal_day p x) ((L.day p P).homog hx)

omit [SplitResult] in
lemma image_iff (x i) :
    x ∈ L.image p P i ↔ ∃ y, (H.R P.n).gr.Homog i y ∧ L.day p P y = x := Iff.rfl

lemma image_shine (N x i) :
    x ∈ L.image p P i ↔ ∃ y ∈ (A.score N P).top (A.D P).J i, L.shine N P y = x := by
  let r := (p.recital P).realizes N
  rw [image_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,(r.top i _).mpr ⟨y,hy,rfl⟩, L.shine_play p ..⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (r.top i _).mp hy
    exact ⟨_,hz,(L.shine_play p ..).symm⟩

theorem image_c₁ (N h) :
    L.c₁ P h ∈ L.image p P 2 ↔
      H.c₁ N (p.prepared P).good h ∈ (A.score N P).top (A.D P).J 2 := by
  rw [L.image_shine p N, ← L.shine_c₁ N p.toPowers]
  refine ⟨?_, fun hx => ⟨_,hx,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  have he : y = H.c₁ N (p.prepared P).good h :=
    L.inj_two N p.toPowers (top_diag N hy).1
      ((H.palette G.Pt P N).diagonal_mark _ _)
      (top_diag N hy).2 ((H.palette G.Pt P N).homog_mark _ _) e
  exact he ▸ hy

theorem day_c₁ {x : H.R P.n} (hx : (H.R P.n).gr.Homog 2 x) (h) :
    L.c₁ P h = L.day p P x ↔ H.Kernel d h x := by
  let r := (p.recital P).realizes small
  have hb := top_diag small ((r.top _ _).mpr ⟨x,hx,rfl⟩)
  rw [← L.shine_c₁ small p.toPowers, ← L.shine_play p small, (p.recital P).kernel small]
  exact ⟨L.inj_two small p.toPowers
    ((H.palette G.Pt P small).diagonal_mark _ _) hb.1
    ((H.palette G.Pt P small).homog_mark _ _) hb.2, congrArg _⟩

theorem image_all (h) :
    L.c₁ P h ∈ L.image p P 2 ↔
      ∀ r, IsTraceClass (graphOp H (P.edgeC G.Pt r h)) :=
  (L.image_c₁ p small h).trans ((p.recital P).top small h)

omit [G.DivPull] [HaveOmega k] in
theorem ring_graph (N) (r : PairIdx P.n) (b : CcOnC (P.perm r)) :
    H.c₁ N (p.prepared P).good (P.graphC G.Pt r b) ∈ (A.score N P).top (A.D P).J 2 ↔
      IsTraceClass (graphOp H b) :=
  ((p.recital P).top N _).trans
    ((H.exists_kernel_iff d p.trace _).symm.trans (H.exists_kernel_graph_iff d p.trace _ _))

/-- cart:localtarget criterion. -/
theorem local_graph (r : PairIdx P.n) (b : CcOnC (P.perm r)) :
    L.c₁ P (P.graphC G.Pt r b) ∈ L.image p P 2 ↔ IsTraceClass (graphOp H b) :=
  (L.image_c₁ p small _).trans (ring_graph p small r b)

theorem unary (i f) :
    L.c₁ P (P.unaryC G.Pt i f) = L.day p P (d f • H.e i) := by
  rw [← L.shine_c₁ small p.toPowers]
  exact congrArg _ ((p.recital P).unary small i f)

theorem graph (r : PairIdx P.n) (b : CcOnC (P.perm r))
    (t : IsTraceClass (graphOp H b)) :
    ∃ x, H.KernelGraph b x ∧ H.squareAct x = H.average b ∧
      L.c₁ P (P.graphC G.Pt r b) = L.day p P (H.onPair r x) := by
  obtain ⟨x,h,e,f⟩ := (p.recital P).graph r b t
  rw [← L.shine_c₁ small p.toPowers]
  exact ⟨x,h,e,congrArg _ (f small)⟩

omit [SplitResult] in
lemma divisor_mul (x) {i} (hi : 0 < i) {y} (hy : y ∈ L.diagonal P)
    (hh : (L.ring P).Homog i y) :
    L.c₁ P x * y = 0 :=
  (L.lamp.b P).mul_zero hi (L.diag_c₁ x).1 (L.diag_c₁ x).2 hy hh

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Lens
