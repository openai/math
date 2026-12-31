module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary.UnaryBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.StablePull

/-!
# Seeing a strict wire on the unary chart
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary

open Forms CategoryTheory Cardinal

variable {k : Type} [Field k] {G : Ground} {A : Arena G}
  {W : Wires A k} {P : Pool W.Live} {d : Model k P}
  {M : Type} {B : Stage (fun _ : M => d)} {pose : G.Z → M}
  {s : Scores A d.R} [s.Play d]
  (u : B.Unary s pose)
include u

variable {R : CommAlgCat.{0} k}

/-- A strict reading on one row lifted to the chart after motion. -/
lemma single_chart (ρ : R →ₐ[k] d.R)
    (hr : ∀ x, s.Strict (ρ x)) {i} (hi : ∀ x, ρ x ∈ d.onWord {i})
    {J : Set P.I} (hJ : #J < P.κ) :
    ∃ p : P.Move, p i ∉ J ∧
      ∃ l : R →ₐ[k] B.Chart,
        (∀ x, l x ∈ B.word {p i}) ∧ ∀ x, B.read (pose 1) (l x) = d.move p (ρ x) := by
  let e := (Equiv.ofBijective pose u.pose_bijective).symm
  let f (a : M) := s.translate (e a) ρ (fun x => (hr x).rat)
  let g := AlgHom.pi f
  obtain ⟨p,hp,h⟩ := B.fresh_observables (Set.range g) (by
    rintro _ ⟨x,rfl⟩; exact u.family_bg (hr x) (hi x)) (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact (Commute.all ..).map g) J hJ
  let g' := AlgHom.pi fun a => (d.move p).comp (f a)
  have h' x : B.Obs {p i} (g' x) := h _ (Set.mem_range_self x)
  exact ⟨p,hp,g'.codRestrict B.chartAlg (fun x => ⟨_,h' x⟩), h',fun x =>
    congrArg (d.move p) (u.family_one (hr x).rat)⟩

variable [KAction W.scalar] {F : W.Frame d} (hg : F.Good s)
variable {X : W.C} (hX : 0 < W.size X) (ρ : R →ₐ[k] W.End X)

/-- A strict reading on any positive wire lifted to the chart.
Placement is on a single row and may avoid any small set of rows. -/
lemma place_chart (hr : ∀ x, W.score.Strict (KEnd.hom (ρ x))) {J : Set P.I} (hJ : #J < P.κ) :
    ∃ i ∉ J, ∃ (hi : P.wire i = ⟨X,hX⟩) (l : R →ₐ[k] B.Chart), (∀ x, l x ∈ B.word {i}) ∧
      ∀ x, B.read (pose 1) (l x) = hg.toSound.place (P.single _ _ hi) (ρ x) := by
  obtain ⟨i,hi,_⟩ := P.fresh J hJ ⟨X,hX⟩
  let w := P.single _ _ hi
  obtain ⟨p,hp,l,hl,h⟩ := u.single_chart ((hg.toSound.place w).comp ρ)
    (fun x => (hg.pres w).strict (hr x))
    (i := i) (fun x => by rw [← Pool.Word.rows_single _ _ hi]; exact hg.mem ..) hJ
  exact ⟨_,hp,(p.label i).trans hi,l,hl,fun x => (h x).trans (hg.move w p _)⟩

variable [Points k] [(s.meter k).HasSt d] [KTensor W.scalar]

include hg hX

lemma vWire_chart (hs : F.WireStable (s.meter k))
    (hr : ∀ x, W.score.Strict (KEnd.hom (ρ x))) (p : Phi R) :
    F.vWire (s.meter k) X ρ p ∈
      Set.range ((s.meter k).v (R := CommAlgCat.of k B.Chart) d (B.read (pose 1))) := by
  obtain ⟨i,_,hi,l,_,e⟩ := u.place_chart hg hX ρ hr (J := ∅) (by simpa using P.pos)
  have e' := AlgHom.ext (φ₁ := (B.read (pose 1)).comp l)
    (φ₂ := (hg.toSound.place (P.single _ _ hi)).comp ρ) e
  have h : (s.meter k).Rational (R := CommAlgCat.of k B.Chart) (B.read (pose 1)) := u.rat
  refine ⟨Phi.map (CommAlgCat.ofHom l) p, (h.v_comp d (CommAlgCat.ofHom l) p).symm.trans ?_⟩
  change (s.meter k).v d ((B.read (pose 1)).comp l) p = _
  rw [e']
  exact hs.place hg.toSound (P.single _ _ hi) (ρ := ρ) (fun x => (hr x).rat) p
