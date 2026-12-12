module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HodgeCoefficients
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SectionGenerators
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags

/-!
# Archimedean chart of a block

*Arithmetic estimates* H. `Plays` asks for:
* locally constant polarizing Hermitian form, and weight-zero polarized
  Hodge structures in given range,
* compatibility with the integral marking changes,
* horizontal variation on each punctured line separately, no requirement
  horizontally between fibers,
* generator (co)vectors Hodge along the auxiliary section.

Unless otherwise stated, the polarization convention is of the
preceding development; see `OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal` as well as
`OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing`. Calmly allows some generalizations, e.g.
the pairing itself needn't be integral from our point of view.
The lattice is present, the Hermitian form nondegenerate,
with `Antipodal` for weight zero. Uses VHS conventions also from One.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Matrix OAI.NumberTheory.Transcendence.MumfordTate.H OAI.NumberTheory.Transcendence.MumfordTate.Spec Filter _root_.Topology OAI.NumberTheory.Transcendence.IteratedPeriods

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [Fintype I] [DecidableEq I]

def MarkedBlock.bell (b : MarkedBlock P I) : Bool → Bell P I
  | false => b.gen
  | true => b.dual

def MarkedBlock.turn (b : MarkedBlock P I) (x y : P.Y) (p : P.co x = P.co y) : Mat I :=
  (b.change x y p).val.map (Int.castRingHom ℂ)

theorem MarkedBlock.turn_unit (b : MarkedBlock P I) (x y : P.Y) (p : P.co x = P.co y) :
    IsUnit (b.turn x y p) :=
  (b.change x y p).isUnit.map (Int.castRingHom ℂ).mapMatrix

structure ArchChart (b : MarkedBlock P I) where
  B : P.Y → Pairing I
  F : P.Y → Filtration I

namespace ArchChart
variable {b : MarkedBlock P I} (E : ArchChart b)

structure Plays (N : ℕ) : Prop where
  antipodal (x) : Antipodal (E.B x) 0 (E.F x)
  fits (x) : FlagInterpolation.Fits N (E.F x)
  pair_local : IsLocallyConstant E.B
  pair_change (x y p) : (b.turn x y p)ᴴ * (E.B y).Q * b.turn x y p = (E.B x).Q
  change (x y p) : E.F y = push (b.turn x y p) (E.F x)
  horizontal (g : ℂ → P.Y) (z : ℂ)
    (hc : ContinuousAt g z)
    (hb : ∀ᶠ w in 𝓝 z, P.base (g w) = P.base (g z))
    (ha : AnalyticAt ℂ (P.z ∘ g) z) :
    VHS.Horizontal (E.F ∘ g) z
  tones (x) (hx : x ∈ P.landing) (hot : Bool) (i : (b.bell hot).Name) :
    Tone hot (E.F x) (fun j => (b.bell hot).note i x j)

def gauge (hot : Bool) (i : (b.bell hot).Name) (x : P.Y) : ℝ :=
  pitch hot (E.B x) (fun j => (b.bell hot).note i x j)

variable {E} {N : ℕ}

theorem Plays.gauge_change (h : E.Plays N) (hot : Bool)
    (i : (b.bell hot).Name) (x y : P.Y) (p : P.co x = P.co y)
    (hx : x ∈ P.landing) :
    E.gauge hot i x = E.gauge hot i y := by
  unfold gauge
  rw [← pitch_change hot (b.turn_unit x y p) (h.pair_change x y p)]
  apply congrArg; symm
  cases hot
  · have e : (fun j => (b.gen.note i y j : ℂ)) =
        b.turn x y p *ᵥ fun j => (b.gen.note i x j : ℂ) := by
      rw [b.gen_move i x y p hx]
      exact funext ((Int.castRingHom ℂ).map_mulVec _ _)
    simp only [MarkedBlock.bell, e, frameCoords, Bool.false_eq_true, ↓reduceIte]
    rw [mulVec_mulVec, mat_inv_mul (b.turn_unit x y p), one_mulVec]
  · have e : b.dual.note i y ᵥ* (b.change x y p).val = b.dual.note i x := by
      rw [b.dual_move i x y p hx, mulVec_transpose, vecMul_vecMul, Units.inv_mul, vecMul_one]
    simp only [MarkedBlock.bell, ← e]
    exact (funext ((Int.castRingHom ℂ).map_vecMul _ _)).symm

lemma Plays.gauge_locally (h : E.Plays N) (hot : Bool) (i : (b.bell hot).Name) (t : T) :
    ∃ a : ℝ, ∀ᶠ t' in 𝓝 t, ∀ x, P.co x = (t', P.aux t') → E.gauge hot i x = a := by
  have lands (u : T) (x : P.Y) (e : P.co x = (u,P.aux u)) : x ∈ P.landing := by
    change _ = P.aux (P.co x).1
    rw [e]
    exact congrArg Prod.snd e
  obtain ⟨x,hx⟩ := P.exists_over (P.aux_mem t)
  refine ⟨E.gauge hot i x, ?_⟩
  have hm := P.local_co.isOpenMap.image_mem_nhds (Filter.Eventually.and
    ((b.bell hot).local_note i x (lands _ _ hx)) (h.pair_local.eventually_eq x))
  rw [hx] at hm
  filter_upwards [((continuous_id.prodMk P.aux_cont).tendsto t) hm] with t' ht y hy
  obtain ⟨z, ⟨hn,hb⟩, hz⟩ := ht
  rw [h.gauge_change hot i y z (hy.trans hz.symm) (lands _ _ hy)]
  unfold gauge
  rw [hb,hn (lands _ _ hz)]

lemma Plays.gauge_le (h : E.Plays N) {s : Set T} (hs : IsCompact s)
    (hot : Bool) (i : (b.bell hot).Name) :
    ∀ᶠ a in atTop, ∀ x ∈ P.landing, P.base x ∈ s → E.gauge hot i x ≤ a := by
  choose c hc using h.gauge_locally hot i
  obtain ⟨u,-,hu⟩ := hs.elim_nhds_subcover _ (fun t _ => hc t)
  have he : ∀ᶠ a in atTop, ∀ t ∈ u, c t ≤ a :=
    (eventually_all_finset u).mpr fun _ _ => eventually_ge_atTop _
  filter_upwards [he] with a ha x hx hb
  obtain ⟨t, ht, hg⟩ := Set.mem_iUnion₂.mp (hu hb)
  exact (hg x (Prod.ext rfl hx)).trans_le (ha t ht)

end ArchChart
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
