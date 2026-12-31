module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Chill
import OAI.NumberTheory.Langlands.LatticeModifications.Sigma

/-! # A uniform chip cap sponsoring every small register -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
open Filter Rates _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {I : Type} {o : Beacon B I} {l : S.Scope o.p}
  {U : UFrame I} {y : ℕ → S.QuakeShape}
  {r : Station I l y} {A : Badges}

  {k : ℕ} {h : Neutral l.perm ((y k).profile false).word}
open Drift FieldSetup

/-- Weather permitting painting with the given compact colors. -/
structure Season (r : Station I l y) (U : UFrame I) (A : Badges) (k : ℕ)
    (fast wide : Badge) (C : Set S.clock.Color) : Prop where
  valid : r.Valid U A
  slots : A.slots = {k}
  ahead : ∀ᶠ i in U.f, ((r.v i).quake k).Ahead
  fastest : FastestChip U A r.x (Function.swap r.micro) fast
  tight : (r.x wide).radius = none
  mem : wide ∈ A
  micro : ∀ᶠ i in U.f, r.micro i fast = r.micro i wide
  side : ∀ᶠ i in U.f, ∀ b ∈ A, (r.s i).side b.col = false
  color : ∀ᶠ i in U.f, (r.s i).color wide.col ∈ C

structure Active (U : UFrame I) (g : Shift r A) (wide : Badge) : Prop where
  zero : g.reserve wide 0
  one : g.reserve wide 1
  micro : ∀ᶠ i in U.f, g.m i = r.micro i wide

variable {w : S.clock.Panel → ℝ} {T : Tray l ((y k).one false h)}
local notation "spray" => ClockData.spreadAxes S.clock

def Voucher (z : k ∈ A.slots) (g : Shift r A) (T : Tray l ((y k).one false h)) (m : T.ι)
    (f : Fleck r.v k) (w : S.clock.Panel → ℝ) (v : Viewport U)
    (d' d c : ℝ) (loss : T.ι → ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∀ᶠ i in U.f, ∀ P, T.Placed (q := (r.v i).quake k) (s := false) (h := h) P d' →
    (P m).root.center.string false ∈ f.center i →
    r.Paint (A := A) ⟨k,z⟩ P (g.m i) (spray w) (v.width i*d) c c δ loss
      (g.image i (v.width i*d*c)) (g.stock i).target

abbrev job (A : Badges) (f : Fleck r.v k) :=
  r.lease A f (page r A)

variable [Serre.Available.{0}]

def Fund (U : UFrame I) (z : k ∈ A.slots) (g : Shift r A)
    (T : Tray l ((y k).one false h)) (w : S.clock.Panel → ℝ) (J : ℝ) : Prop :=
  ∀ {hc : (page r A).Valid U} {v : Viewport U} {d'} {fs : T.ι → Fleck r.v k},
    Register U T w d' fs →
    let L j := job A (fs j)
    (∀ j, (L j).Roof hc v) →
    ∀ {m : T.ι} {d a b c : ℝ}, 0 < d → 0 < a → a < b → b < c → c < J →
    ∀ {loss : T.ι → ℝ}, (∀ j, loss j ≤ a) →
    Voucher z g T m (fs m) w v d' d c loss →

    (c-b)*d * (∑ j, (T.foot j).area*(simplexVol (spray w) a-simplexVol (spray w) (loss j))) *
        r.s0.sigma A ≤ clip (g.optic v (vault L hc v d c)) ⊥ ((c-b)*d)

omit [Serre.Available] in
private lemma voucher_cut {z : k ∈ A.slots} {g : Shift r A} {i}
    {P : T.ι → SeedPatch ((r.v i).quake k) false}
    {m u c a δ loss}
    (p : r.Paint (A := A) ⟨k,z⟩ P m (spray w) u c c δ loss
      (g.image i (u*c)) (g.stock i).target) (le : a ≤ c) :
    r.Paint (A := A) ⟨k,z⟩ P m (spray w) u a c δ loss
      (g.image i (u*c)) (g.stock i).target := by
  intro _ _ e x j G d hx he t k hk
  exact p e x j G d hx he t k ⟨hk.1,hk.2.trans_le le⟩

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma eps {x y z r : ℝ} (h : ∀ ε, 0 < ε → ε < 1 → (1-ε)*x*y*z ≤ r) :
    x*y*z ≤ r := by
  have e : Tendsto (fun ε => (1-ε)*x*y*z) (𝓝[>] (0 : ℝ)) (𝓝 (x*y*z)) := by
    simpa using ((((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
      (show Tendsto id (𝓝 0) (𝓝 0) from tendsto_id)).const_sub
      1).mul_const x).mul_const y).mul_const z
  exact le_of_tendsto e (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) (fun _ p => h _ p.1 p.2))

lemma funds [HaveLocale] {fleet : Fleet B.rates o.p}
    (mem : ∀ i, fleet.has (o.out i).vox)
    (gear : fleet.gears S.chassis = B.gears)
    (paint : Fleet.Painter.{0} fleet l)
    (ice : IcingPlus fleet.has l)
    (U : UFrame I)
    (ord : (y k).Ordinary)
    (nw : S.clock.Native o.p ((y k).order false) w)
    {C : Set S.clock.Color} (comp : IsCompact C) (good : ∀ t ∈ C, Ordered o.p (y k) false t)
    {M : Finset ((y k).one false h).Coast}
    (pair : (M : Set ((y k).one false h).Coast).Pairwise Wall.Shape.Coast.Apart)
    (N : ℕ) :
    ∃ j > (0 : ℝ), ∀ {r : Station I l y} {A : Badges} {fast wide}, Season r U A k fast wide C →
      ∀ {T : Tray l ((y k).one false h)} {V}, T.Spaced M V → Fintype.card T.ι ≤ N →
      ∀ {g : Shift r A}, Active U g wide →
      ∀ z, Fund U z g T w (j * (r.x wide).width) := by

  obtain ⟨p,hp,P⟩ := paint (y k) ord false (spray w) nw.spreadAxes comp good
  obtain ⟨q,hq,Q⟩ := chill ice pair comp good 1
  obtain ⟨G,hG,L⟩ : ∃ G > (0 : ℝ), ∀ i, G ≤ spray w i := by
    cases isEmpty_or_nonempty S.clock.Osc
    · exact ⟨1,one_pos,isEmptyElim⟩
    obtain ⟨i,h⟩ := Finite.exists_min (spray w)
    exact ⟨_,nw.pos i.1,h⟩
  refine ⟨min p (q*G/(N+1)), by positivity, ?_⟩
  intro r A fast wide s T V sp card g active z
    hc v d' fs reg Ls roof m d a b c hd ha hab hbc fee loss hLoss vc
  obtain ⟨δ,hδ,vc⟩ := vc
  rw [min_mul_of_nonneg _ _ (r.x wide).width_pos.le, lt_min_iff] at fee
  have big : Tendsto (fun i => r.micro i wide) U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr (s.valid.flight.big _ s.mem)
  have qc : c * ((N+1 : ℕ) : ℝ) ≤ q * G * (r.x wide).width := by
    push_cast
    rw [← le_div_iff₀ (by positivity : 0 < (N:ℝ)+1), ← div_mul_eq_mul_div]
    exact fee.2.le
  have Q' := big.eventually
    (Q hG (ha.trans (hab.trans hbc)) qc (Nat.succ_pos _) sp (card.trans N.le_succ))
  obtain ⟨n,hn⟩ := T.eventually_level.exists
  apply eps

  intro ε he he'
  obtain ⟨bd,-,pay⟩ := P s.valid ⟨k,z⟩ s.slots rfl
    _ s.fastest.1 _ s.mem s.tight ha hab hbc fee.1 he he' hδ n (fun j => (T.foot j).mask) loss hLoss
  refine g.spend (z := ⟨k,z⟩) (s := false) (bd := bd) s.valid (vault_covers roof hd c)
    (g.settle (big.congr' (EventuallyEq.symm active.micro))) ?_
  filter_upwards [reg.placed ord m,s.ahead,vc,pay,Q',s.valid.flight.top_speed s.fastest,
    s.side,s.micro,s.color,active.micro] with i pc ahead vc pay cold speed side same col mg
  obtain ⟨R,placed,center⟩ := pc
  have hu := mul_pos (v.width_pos i) hd
  refine ⟨R,placed.area,?_,?_⟩
  · intro j x inx hx
    rw [reg.zone placed ahead nw hu _ (center j)] at hx
    exact Set.mem_iUnion₂.mpr ⟨j,Set.mem_univ _,⟨z,hx⟩,inx⟩
  nth_rw 1 [mg] at vc
  have ans := pay speed (side _ s.fastest.1) (side _ s.mem) col same
    (o.out i).vox (mem i) g.reserve active.zero active.one R placed.mask (placed.snug hn) _ hu
    (fun hb => cold ahead hb _ col placed hu L _ (mem i))
    _ (g.stock i).target_pos (voucher_cut (T := T) (vc R placed (center m)) (hab.trans hbc).le)
  rwa [gear] at ans

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
