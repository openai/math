module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Expo
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lights
public import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReady
public import OAI.NumberTheory.Langlands.DiscriminantBound
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Launching a window

Interface between restriction/incidence and our campaigns.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open _root_.Filter FinPlace Incidence Restr Real

variable {p : Pace} {L : GField}

@[expose] public section

structure Port (p : Pace) (L : GField) where
  s : Finset (FinPlace L)
  P : Route s L.G
  logP (v) : P.logP v = log v.val.p.val
  n (v) : P.n v = v.val.toPlace.weight
  frob (v g) : P.frob v g = v.val.arFrob ℚ * g
  clear (v) : v ∈ P.active → (ratEquiv.symm v.val.p).Unram L
  covers (w : FinPlace L) : log w.p.val ∈ Set.Icc p.T (p.T+2) →
    ∃ v, v ∈ P.active ∧ v.val = w
  fair : p.Fair
  scale : P.toScale = p.gauge

def Port.Makes (b : Port p L) : Prop :=
  ∀ (D Z : Finset L.G), Many p D → RegularSet L p.R D → Many p Z →
    Run p b.P (RegularSet L p.R) D ∧
    ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
      ∃ B : Panel.Bundle Ω, B.panel.rate = rate ∧ Nonempty (Expo p b.P D Z B.X)

end

private theorem start (fair : p.Fair) {c r : ℝ} (hc : Threshold c) {q : Request L L}
    {bad : Finset Nat.Primes} (ready : Ready c r q bad p.gauge) (ha : q.anchor ∈ q.primes)
    (cov : ∀ a : Nat.Primes, log a.val ∈ Set.Icc p.T (p.T+2) → a ∈ q.primes ∧ a ∉ bad)
    (rd : log (NumberField.rootDiscr L) ≤ p.R)
    (hr : ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
      Nonempty (Result Ω q r rate)) :
    ∃ b : Port p L, b.Makes := by
  classical
  let b : Port p L := {
    s := q.places
    P := route q bad p.gauge id
    logP := fun _ => rfl
    n := fun _ => rfl
    frob := fun v g => by
      change (q.place v).arFrob ℚ * g = _
      have eq : GField.incl q.le = RingHom.id L :=
        RingHom.ext fun x => L.emb.injective (GField.emb_incl _ x)
      rw [Request.place,eq,restrict_id]
    clear := fun v hv => ready.unram _ hv.1
    covers := fun w hw => by
      obtain ⟨m,h⟩ := cov w.p hw
      exact ⟨⟨w,(q.mem_places w).mpr m⟩,⟨h, hw.2.trans (show p.T+2 ≤ 2*p.R from
        by linarith [fair.room,fair.large])⟩,rfl⟩
    fair := fair
    scale := rfl
  }
  obtain ⟨w,e⟩ := p_surjective (K:=L) q.anchor
  let v : q.V := ⟨w,(q.mem_places w).mpr (e.symm ▸ ha)⟩
  refine ⟨b, fun D Z m reg hZ => ?_⟩
  obtain ⟨test⟩ := hr Unit 1 one_pos
  have run : Run p b.P (RegularSet L p.R) D :=
    ⟨(hc.full ready test.valid test.bounded rd).toRegular, fair,rfl,m,reg⟩
  refine ⟨run,fun Ω _ _ rate pos => ?_⟩
  obtain ⟨z⟩ := hr Ω rate pos
  have ok := hc.full ready z.valid z.bounded rd
  let x (j : q.A) := if j = none then b.P.H else 0
  let a (u : q.V) := if u = v then -b.P.d / q.world.n v else 0
  have ne : q.world.n v ≠ 0 := (run.npos v).ne'
  have ha : q.world.degree a = b.P.d := by
    simp [World.degree,World.dot,a,mul_div_cancel₀ _ ne]
  have hx : Restr.width x = b.P.H := by simp [Restr.width,x]
  refine ⟨{ C := z.C, D := z.D, panel := z.panel, X := z.diagram.box x a },
    z.rate_eq,
    run.expo (ok.incidence hx ha ok.taps le_rfl ok.taps le_rfl) hZ⟩

variable {F K : Type} [Field F] [NumberField F]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {i : ClosureHom ℚ F} {R : Rows (AbsGal F) K}
  {H : OpenSubgroup (AbsGal F)} {k : ℕ} {p : ℕ → Pace}

public theorem Lights.launch [WaveReady] [PNT.DiscBound] (t : Lights i R H k) (h : Rush p)
    {C : ℝ} (hc : 0 < C) :
    ∀ᶠ j in U.f, ∃ b : Port (p j) (t.L ⌈C*(p j).T⌉₊), b.Makes := by
  obtain ⟨c,ht⟩ := WaveReady.incidence
  obtain ⟨r,-,hr⟩ := WaveReady.restrict
  let S := (eventually_cofinite.mp t.clear).toFinset
  have clear a (ha : a ∉ S) (n) : (ratEquiv.symm a).Unram (t.L n) :=
    of_not_not fun hh => ha ((Set.Finite.mem_toFinset _).mpr fun he => hh (he n))
  obtain ⟨a,alarge,agood⟩ : ∃ a : Nat.Primes, 29 ≤ a.val ∧ a ∉ S := by
    obtain ⟨l,ge,pr⟩ := Nat.exists_infinite_primes (max 29 (S.sup Subtype.val + 1))
    exact ⟨⟨l,pr⟩,le_of_max_le_left ge, fun hm =>
      (Finset.le_sup (f:=Subtype.val) hm).not_gt (le_of_max_le_right ge)⟩
  let bad := insert a S
  have ub x : ∀ᶠ j in U.f, x ≤ (p j).R := by growth [h.R]
  have big : ∀ᶠ j in U.f, ∀ q ∈ bad, log q.val < (p j).T :=
    (eventually_all_finset _).mpr fun _ _ => by growth [h.T]
  obtain ⟨B,hB⟩ := t.growth
  have disc (x : ℝ) : ∀ᶠ j in U.f,
      B*(⌈C*(p j).T⌉₊ + 1 : ℝ) + x ≤ (p j).R := by
    growth unfold [Pace.R] [h.t,h.T,h.logT,hc]
  filter_upwards [h.fair,big,ub c,ub r,ub (log a.val),ub bad.card,
    disc (∑ q ∈ S, log q.val)] with j fair large cb rb ab sc disc
  let L := t.L ⌈C*(p j).T⌉₊
  let batch := PNT.primes.through (exp ((p j).T+2))
  let q : Request L L := ⟨le_rfl,insert a (need L (p j).R ∪ batch), ∅, a⟩
  have valid : q.Valid := ⟨alarge,clear _ agood _⟩
  have ready : Ready c r q bad (p j).gauge :=
    ⟨valid,fair.valid,cb,rb,ab, fun _ hm =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hm),
      fun _ e => clear _ (fun hs => e (Finset.mem_insert_of_mem hs)) _,
      Finset.mem_insert_self ..,sc⟩
  refine start fair ht ready (Finset.mem_insert_self ..) ?_ ?_ (hr q valid)
  · intro v hv
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
      ((PNT.Size.mem_through _).mpr ((log_le_iff_le_exp (PNT.primes.pos v)).mp hv.2))),
      fun e => (large v e).not_ge hv.1⟩
  · have un : UnramifiedOutside L S := by
      intro v hv
      rw [← ratEquiv.symm_apply_apply v]
      exact clear _ hv _
    have pos : (0 : ℝ) < |(NumberField.discr L : ℝ)| := by
      exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero L)
    have dp : (0 : ℝ) < L.d := by exact_mod_cast L.d_pos
    rw [NumberField.rootDiscr_def,Int.cast_abs,log_rpow pos,mul_comm,←div_eq_mul_inv]
    exact (PNT.DiscBound.upper un).trans (le_trans
      (add_le_add ((log_le_iff_le_exp dp).mpr (hB _)) le_rfl) disc)

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
