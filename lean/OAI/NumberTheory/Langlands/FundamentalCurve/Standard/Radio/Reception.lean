module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Plug
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Checks

/-!
# Correctness of the measurements on the standard curve
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

open Canvas Forms
variable {k l : Type} [Field k] [Field l] {D : Clock k} {e : Retag k l}
variable {C : Canvas l} {r : Link e D (complete C.span)}
variable {R : Reception r} {L : C.Card} {I : Cof}
variable [GalCompact C.K]
variable {T : Type} {P : Port D I T}
variable {F : Type} [Field F] [NumberField F] {η : ClosureHom ℚ F}
variable {a : C.Here (KF C.K η) (stageId I)}
variable (u : Plug R L a P)

/-- Colors given by the pointing. -/
def Pointed (μ : Ink F P) : Prop :=
  ∀ J (d : Earlier J I), Parses (nextA a d) (jacket R L J)
    (nextP R L a d u) (μ J d)

theorem pointed [Finite T] (h : L.label.Universal) (c : C.Census) (g : R.Heard I) :
    ∃! μ, Pointed u μ :=
  let p J d := parses (nextA a d) (jacket R L J) (nextP R L a d u)
    c (jacket_sound R L h J (g.shrink d))
  ⟨fun J d => (p J d).exists.choose,fun J d => (p J d).exists.choose_spec,
    fun _ t => funext fun J => funext fun d => (p J d).unique (t J d) (p J d).exists.choose_spec⟩

variable {u} {μ : Ink F P}
variable [Points k] [Points l] [HaveOmega k] [Fintype T] [DecidableEq T]
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
variable {V : TimedVerse a i} {B : SheetBundle P j}

theorem true_reading
    (h : L.label.Universal) (c : C.Census) (g : R.Heard I)
    [Stabilizers C.K] (w : C.World)
    (pick : PickUp e)
    {U : C.Scorebook} (native : Rightful C.span U)
    {H : Harmonic C.K} [Reading.Law H] (q : Audition U L (sound H))
    (p : Pointed u μ)
    (m : Matches R L a u V B)
    (X : HilbRep (ZF C.K η)) [FiniteDimensional ℂ X] (b : OrthonormalBasis i ℂ X)
    (hc : CoeffFor X b V) (hu : X.Unitary)
    (v : FinPlace F) (hv : v.p ∈ I.val) {z} (hz : z ∈ frobs C.K η v) :
    Reads B μ v (X.ρ z).toLinearMap.charpoly.roots := by
  classical
  let := Fintype.ofFinite (Leaves (KF C.K η))
  constructor
  · obtain ⟨J,d,a',⟨t⟩⟩ := c.canChoose v a
    exact ⟨J,d,lit_from _ _ _ _ t (p J d)⟩
  refine ⟨_,_,m.listen g pick native,fun J d A f => ?_⟩
  obtain ⟨t,x⟩ := flashes _ _ _ c (jacket_sound R L h J (g.shrink d)) (p J d) f
  exact ⟨_,_,((m.postpone d).twist x).listen (g.shrink d) pick native,
    radio (i := stageId I) (j := stageId J) H v X b d V t.timed w q rfl hc hu hv (t.signs _) hz⟩
omit [GalCompact C.K] in
theorem true_continuity
    (g : R.Heard I) (pick : PickUp e)
    {U : C.Scorebook} (native : Rightful C.span U)
    {H : Harmonic C.K} (q : Audition U L (sound H)) (d : Resounds (sound H))
    {K : OpenSubgroup C.K} {a : C.Here K (stageId I)}
    {u : Plug R L a P} {V : TimedVerse a i}
    (m : Matches R L a u V B) :
    ∃ b, listen B (Continuous (fun t : Time => beat V (Disc.of t))) b := by
  classical
  let := Fintype.ofFinite (Leaves K)
  rw [q.continuity d rfl]
  exact ⟨_,m.listen g pick native⟩
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open Sites Shape Canvas
variable {k l : Type} [Field k] [Field l] {D : Clock k} {e : Retag k l}
variable {C : Canvas l} {r : Link e D (complete C.span)}
variable (R : Reception r) (L : C.Card) {I : Cof}
variable {K : OpenSubgroup C.K} (a : C.Here K (stageId I))
variable {i : Type} [Fintype i] [DecidableEq i]

/-- Availability of the inputs (then use `pointed`). -/
theorem pullout (V : TimedVerse a i) :
    ∃ (P : Port D I (Leaves K)) (u : Plug R L a P) (B : SheetBundle P i), Matches R L a u V B :=
  ⟨_,Knot.refl _,_,Aligned.refl _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
