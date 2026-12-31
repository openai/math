module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Steady
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.PortBasic
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Palette pressure proof
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open GlobalLanglandsGroup Classical
open scoped ComplexConjugate

variable [PeriodRings]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {z : Spot F}
    {a : Anchor e ℓ z} {X Y : FRep (QpBar ℓ) (AbsGal F)}

section
omit [PeriodRings]

variable (a)

private def send (i j : Ink) (g : fieldMask e) : Ink :=
  if g ∈ a.t.U then i else j

private lemma send_one (i j) : send a i j 1 = i := by simp [send]

private lemma send_hit (i j) {g} (h : a.t.Hit g) : send a i j g = j := by
  refine ite_eq_right (fun hg => a.t.outside ?_)
  change a.t.σ ∈ a.t.U
  simpa using a.t.U.mul_mem hg (a.t.U.inv_mem h)

private lemma send_lc (i j) : IsLocallyConstant (fun g => (send a i j g).tint) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  by_cases h : g ∈ a.t.U
  · filter_upwards [a.t.U.isOpen.mem_nhds h] with x (hx : x ∈ a.t.U)
    simp [send,h,hx]
  · filter_upwards [a.t.U.isClosed.isOpen_compl.mem_nhds h] with x (hx : x ∉ a.t.U)
    simp [send,h,hx]


private lemma send_mul (i j) {g} (h : g ∈ a.t.U) (x) :
    (send a i j (g*x)).tint = (send a i j x).tint := by
  have hm : g * x ∈ a.t.U ↔ x ∈ a.t.U := a.t.U.mul_mem_cancel_left h
  simp [send,hm]

variable (X Y)

private def blocks : Fin 4 ⊕ Fin 4 → FRep (QpBar ℓ) (AbsGal F)
  | .inl i => if i = 0 then X else 1
  | .inr _ => Y

omit [NumberField F] in
private lemma all_blocks {P : FRep (QpBar ℓ) (AbsGal F) → Prop}
    (hx : P X) (hy : P Y) (h1 : P 1) : ∀ i, P (blocks X Y i)
  | .inl i => by rw [blocks]; split <;> assumption
  | .inr _ => hy

end


variable [Glass] [GeoAPI] [SatakeAPI K] [LiftAPI K]
    [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [Plant K]
    (L : ∀ q, Port K q) [Locator L] [ArchPressure L]

private lemma run (g : Ground K e ι) (nc : ∀ g : fieldMask e, ¬Chord g)
    (hx : Stable K ι a X) (hy : Stable K ι a Y)
    {δ k} (t : Tray K e ι z.prime a.t.l δ k X Y)
    (p : Palette) (blend : p.blend (z.geo ι X) = p.ref (z.geo ι Y))
    (ε : ℝ) (he : 0 < ε) :
    -(chime z.prime a.t.n * (L _).gain a.t * glint ε *
      p.score (z.spectral K e ι X) (z.spectral K e ι Y)) ≤
      δ + Real.log z.prime.val * z.prime.val ^ a.t.n * faint ε := by
  let d : ProbeData ι (fieldMask e) := {
    I := Fin 4
    J := Fin 4
    V i := fieldMask.view e (blocks X Y i)
    x g := (send a p.x p.late g).tint
    y g := (send a p.y p.late g).tint
    k := k
    sharp := false
  }
  have stable := all_blocks X Y hx hy Stable.one
  have h : d.Steady K (blocks X Y) a := {
    rep _ := rfl
    stable := stable
    cool i := (stable i).cool
    simple := all_blocks X Y t.simple_x t.simple_y FRep.simple_one
    lc_x := send_lc a _ _
    lc_y := send_lc a _ _
    cm_x _ := Ink.cm _
    cm_y _ := Ink.cm _
    unit_x _ := Ink.unit _
    unit_y _ := Ink.unit _
    chord_invar h := (nc _ h).elim
    chord h := (nc _ h).elim
    interval τ := by
      obtain ⟨b,hb⟩ := t.interval τ
      refine ⟨b, all_blocks X Y (P := fun Z => ∀ a ∈ Z.ht τ, b-k ≤ a ∧ a ≤ b)
        (fun a ha => hb a (.inl ha)) (fun a ha => hb a (.inr (.inr ha))) ?_⟩
      rw [FRep.ht_one]
      exact fun a ha => hb a (.inr (.inl (Multiset.mem_singleton.mp ha)))
    profile := by intro h; cases h
    short := all_blocks X Y (P := fun Z => Z.dim ≤ _) t.short t.long
      (by rw [FRep.dim_one]; exact a.t.l_pos)
    tall _ := t.tall
    fixed _ h := ⟨send_mul a _ _ h,send_mul a _ _ h⟩
    match_hit h := by
      have eq i : z.geo ι (blocks X Y (.inl i)) = if i = 0 then z.geo ι X else 1 := by
        rw [blocks]; split <;> simp [Spot.geo,gRead_one]
      simp only [d,send_one,send_hit a _ _ h,eq]
      exact blend
  }
  have cost (i j : Fin 4) : rate d.k d.sharp - δ ≤ pairScore K e ι
      (blocks X Y (.inl i)) (blocks X Y (.inr j)) := by
    rw [blocks,blocks]
    split
    · exact t.cost_x
    · exact t.cost_one
  suffices d.flash a.t (fun i => z.spectral K e ι (blocks X Y i)) =
      p.score (z.spectral K e ι X) (z.spectral K e ι Y) from this ▸ h.bound L g nc cost he
  have hh : a.t.Hit a.t.σ := by simp [Target.Hit]
  rw [ProbeData.flash,Palette.score,Palette.blend,Palette.ref,map_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have eq i : z.spectral K e ι (blocks X Y (.inl i)) =
      if i = 0 then z.spectral K e ι X else 1 := by
    rw [blocks]; split <;> simp [Spot.spectral,aRead_one]
  apply congrArg
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [ProbeData.spark,d,send_one,send_hit a _ _ hh,eq,map_mul]
  rw [blocks]
  ring


include L in
public theorem palettePressure [SmolderAPI] : PalettePressure K where
  supply g nc z away s _ hl _ _ _ hx := by
    obtain ⟨a,rfl,ha⟩ := anchor L s hl away hx
    have hp := Real.log_pos (show 1 < (z.prime.val : ℝ) by exact_mod_cast z.prime.2.one_lt)
    exact ⟨{
      has := Stable K _ a
      C := chime z.prime a.t.n * (L _).gain a.t
      T := Real.log z.prime.val * z.prime.val ^ a.t.n
      pos := mul_pos (by unfold chime; positivity) (Port.gain_pos ..)
      cool := Stable.cool
      one := Stable.one
      tensor := Stable.tensor g
      bound xx yy t := run L g nc xx yy t
    },ha⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
