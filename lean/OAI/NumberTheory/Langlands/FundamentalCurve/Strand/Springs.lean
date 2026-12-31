module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Zone
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Home

/-! From scalar-frequency wandering captures to stands. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

abbrev Zone.cell (I : Zone) (x : L.Pt) := strip x I.l I.r

/-- Meter support up to a test. -/
def Bounded (V : Set L.Pt) (v : B.R.Place) : Prop :=
  ∀ (X : L.H.C) (r : ℝ), (∀ y ∈ closure V, y X ≤ r) →
    ∀ s, 0 < s →
      B.R.deg ((realizer L).c X ⊗ₒ (v.lock s).quot) ≤ (s * v.weight) * r

structure Springs (p : L.Pt → Zone → B.R.Place) : Prop where
  weight {x} : Away x → ∀ I, (p x I).weight = I.span
  bound {x} : Away x → ∀ I, Bounded (I.cell x) (p x I)
  light {x} : Away x → ∀ (I : Zone) (s ε : ℝ), 0 < s → 0 < ε →
    ∃ f : Gauge L.H, f.mass ≤ s * I.span + ε ∧ ∀ (z : L.Z) J, Zone.Shift z.1.toAdd J I →
      Gauge.Deep ((realizer L).c ((gust z).c f.U.quot)) f.B.rank (p x J) (z.scale * s)

structure PointedStand (p : Set L.Pt → B.R.Place) : Prop extends Stand p where
  bound {x : L.Pt} : Away x → ∀ {V}, Cell V → V ⊆ track x → Bounded V (p V)

open Tower.Level TimeGroup Multiplicative

namespace Springs

variable [Grid L] {p : L.Pt → Zone → B.R.Place} (k : Springs p)

private structure Layout (p : L.Pt → Zone → B.R.Place) (V : Set L.Pt) (v : B.R.Place) : Prop where
  home (x : L.CompactPt) : V = track x.pt → v = B.compact x.label
  away (i : Car L) : Cell V → (V ∩ track (start i)).Nonempty → Away (start i) →
    ∃ I : Zone, V = I.cell (start i) ∧ v = p (start i) I

private lemma exists_layout (p : L.Pt → Zone → B.R.Place) (V : Set L.Pt) :
    ∃ v, Layout p V v := by
  by_cases home : ∃ x : L.CompactPt, V = track x.pt
  · obtain ⟨x,rfl⟩ := home
    refine ⟨B.compact x.label, ?_, ?_⟩
    · intro y e
      apply congrArg B.compact
      obtain ⟨z,h⟩ : y.pt ∈ track x.pt := by rw [e]; exact MulAction.mem_orbit_self ..
      exact (x.label_eq y).mpr ⟨z, CompactPt.isOpenEmbedding_pt.injective h⟩
    · intro i _ r h
      exact (h (show IsCompact (track (start i)) from (track_eq r) ▸ x.compact)).elim
  by_cases c : Cell V
  · obtain ⟨y,hy⟩ := c.nonempty
    let i := car y
    have hy' : y ∈ track (start i) := by
      rw [track_start]
      exact MulAction.mem_orbit_self ..
    rcases c.track_form ⟨y,hy,hy'⟩ with ⟨a,e⟩ | ⟨_,l,r,h,rfl⟩
    · exact (home ⟨⟨_,not_not.mp a⟩, e⟩).elim
    let J : Zone := ⟨l,r,h.1⟩
    refine ⟨p (start i) J, fun x e => (home ⟨x,e⟩).elim, ?_⟩
    rintro j - ⟨z,hz,k⟩ -
    have e := track_eq ⟨z,strip_track hz,k⟩
    rw [track_start, track_start] at e
    rw [← Subtype.ext e]
    exact ⟨J,rfl,rfl⟩
  exact ⟨B.compact none, fun x e => (home ⟨x,e⟩).elim, fun _ h => (c h).elim⟩

omit [Grid L] in
private lemma align {x : L.Pt} (h : Away x) {V} (c : Cell V) (g : V ⊆ track x) :
    ∃ i : Car L, (V ∩ track (start i)).Nonempty ∧ Away (start i) := by
  refine ⟨car x, ?_⟩
  unfold Away
  change _ ∧ ¬ IsCompact (track _)
  rw [track_start]
  obtain ⟨y,m⟩ := c.nonempty
  exact ⟨⟨y,m,g m⟩,h⟩

lemma stand [SlopeTensor B.R] (k : Springs p)
    (w : ∀ v, (B.compact v).weight = 1) :
    ∃ t : Set L.Pt → B.R.Place, PointedStand t := by
  choose t e using exists_layout p
  have home (x : L.CompactPt) := (e _).home x rfl
  refine ⟨t, ⟨home, ?_, ?_⟩, ?_⟩
  · intro V c
    cases c with
    | compact x => rw [home, eta_compact, w, ENNReal.ofReal_one]
    | strip h s =>
      have c := Cell.strip h s
      obtain ⟨i,r,a⟩ := align h c strip_track
      obtain ⟨I,d,u⟩ := (e _).away i c r a
      rw [u,k.weight a,d]
      exact (eta_strip a ..).symm
  · intro V c
    cases c with
    | compact x => exact cheap_home t x (home x) (w _)
    | strip h s =>
      have c := Cell.strip h s
      obtain ⟨i,r,a⟩ := align h c strip_track
      obtain ⟨I,d,u⟩ := (e _).away i c r a
      intro b ε hb he
      rw [u,k.weight a,d]
      obtain ⟨f,cf,deep⟩ := k.light a I _ _ hb he
      refine ⟨f,cf, fun z U v sub => ?_⟩
      have hit : (U ∩ track (start i)).Nonempty := by
        obtain ⟨y,m⟩ := v.nonempty
        obtain ⟨q,hq⟩ := strip_track (sub m)
        change q • _ = z • y at hq
        exact ⟨y,m,z⁻¹ * q, by dsimp; rw [mul_smul,hq,inv_smul_smul]⟩
      obtain ⟨J,rfl,eq⟩ := (e U).away i v hit a
      rw [eq]
      apply deep z J
      intro t ht
      let q : L.Z := (ofAdd t,1)
      change (z*q).1.toAdd ∈ Ioo _ _
      rw [← a.mem, mul_smul]
      exact sub ((a.mem q).mpr ht)
  · intro x h V c g
    obtain ⟨i,r,a⟩ := align h c g
    obtain ⟨I,rfl,u⟩ := (e V).away i c r a
    rw [u]
    exact k.bound a _

end Springs
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
