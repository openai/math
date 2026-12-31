module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Release
public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk
import OAI.NumberTheory.Langlands.LatticeModifications.Pitch
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilAhead
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeStation
import OAI.NumberTheory.Langlands.LatticeModifications.Speeds

/-!
# Deeper single-patch room lies in a mixed-reading plinth job

With site-dependent smallness to fit `Brisk`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup FieldSetup.Scope MGL Filter _root_.Topology
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {r : Station I l y} {A : Badges} {i : I}
  {n k : ℕ} {f : Badge}

def Footfall (S : FieldSetup F) (n : ℕ) (hood : ℕ → Set (Offset S.n F))
    (Ω : AutoSpace S.n F → Set (Offset S.n F)) :=
  ∀ x, ∃ m ≥ n, (∀ g ∈ Ω x, (Offset.adel g)⁻¹ • x ∈ S.levels m) ∧
    ∀ g ∈ Ω x, ∀ g' ∈ Ω x, g⁻¹ * g' ∈ hood m

lemma footfall (S : FieldSetup F) (n : ℕ) (hood : ℕ → Set (Offset S.n F))
    (h : ∀ m, hood m ∈ 𝓝 1) :
    ∃ Ω, (∀ x, Ω x ∈ 𝓝 1) ∧ Footfall S n hood Ω := by
  have hx (x : AutoSpace S.n F) :
      ∃ B ∈ 𝓝 (1 : Offset S.n F), ∃ m ≥ n, (∀ g ∈ B, (Offset.adel g)⁻¹ • x ∈ S.levels m) ∧
        ∀ g ∈ B, ∀ g' ∈ B, g⁻¹ * g' ∈ hood m := by
    obtain ⟨N,hN⟩ := S.levels.exists_mem x
    let m := max n N + 1
    have hx : S.levels m ∈ 𝓝 x :=
      mem_interior_iff_mem_nhds.mp (S.levels.subset_interior_succ _
        (S.levels.subset (le_max_right n N) hN))
    have hx' : ∀ᶠ g in 𝓝 (1 : Offset S.n F), (Offset.adel g)⁻¹ • x ∈ S.levels m :=
      ((show Continuous fun g : Offset S.n F => (Offset.adel g)⁻¹ • x by fun_prop).tendsto
        1).eventually (by simpa)
    have ht : Tendsto (fun z => z.1⁻¹ * z.2)
        (𝓝 (1 : Offset S.n F) ×ˢ 𝓝 1) (𝓝 1) := by
      simpa using ((tendsto_fst (f := 𝓝 (1 : Offset S.n F))).inv.mul
        (tendsto_snd (g := 𝓝 1)))
    obtain ⟨C,hC,D,hD,hCD⟩ := mem_prod_iff.mp (ht (h m))
    exact ⟨_, (hx'.and ((eventually_mem_set.mpr hC).and (eventually_mem_set.mpr hD))),
      m, by unfold m; omega, fun _ hg => hg.1, fun g hg g' hg' => @hCD (g,g') ⟨hg.2.1,hg'.2.2⟩⟩
  choose Ω hΩ hx using hx
  exact ⟨Ω,hΩ,hx⟩

namespace FieldSetup.Scope.Quake

private lemma compress (q : l.Quake) (s : Bool) {w : S.Reading} {v : S.clock.Panel → ℝ}
    (hn : S.clock.Native p (q.shape.order s) v)
    (hw : q.shape.Accepts w s)
    {u : ℝ} (hu : 0 < u)
    {c : ℝ} (ht : q.Toll c) {z : S.clock.Osc → ℝ}
    (hle : ∀ i, z i + c ≤ u * v i.1)
    (L : q.Loupe w) :
    (L.center.loupe (fun _ => s)).shell (u • S.clock.spreadAxes v) ⊆ L.shell z := by
  let d := (q.arr s).boxSpeed p v
  have hd' : Profile.Native (p:ℝ) d := ((q.arr s).boxSpeed_fast p.property.pos hn).toNative
  have hd : Profile.Native (p:ℝ) (u • d) :=
    ⟨fun j => mul_pos hu (hd'.pos j),
      fun j => mul_le_mul_of_nonneg_left (hd'.leg j) hu.le, by
        rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
        exact mul_le_mul_of_nonneg_left hd'.cut hu.le⟩
  have e : q.outDepth s (u • d) = u • S.clock.spreadAxes v := by
    ext i
    simp [outDepth,d,Arrangement.boxSpeed_out,ClockData.spreadAxes]
  rw [← e]
  intro y hy
  exact (Anvil.returns q).of_box ht s hw.startPanel hd
    (((Anvil.ahead q).native _ _ _ hd).mp hy) (by rwa [e])

end FieldSetup.Scope.Quake

namespace Station

def Stores (r : Station I l y) (U : UFrame I) (n : ℕ)
    (hood : ℕ → Set (Offset S.n F))
    (width : I → ℝ) (f : Badge) (R T : ℝ) (X : Plinth r.v k) :=
  ∃ m, ∀ᶠ i in U.f,
    ∃ P : SeedPatch ((r.v i).quake k) (r.s0.side f.col),
      P.mask = X.mask ∧ P.Snug n m (hood m) ∧
      ∀ x ∈ P.room (width i * T) (r.walk f),
        x.Tier m ∧ x ∈ X.zone i (width i • R • r.walk f)

lemma Valid.vault {hood Ω} (hv : r.Valid U A) (hf : f ∈ A.atSlot k)
    (ff : Footfall S n hood Ω)
    {width : I → ℝ} (hw : ∃ d > 0, ∀ᶠ i in U.f, d ≤ width i)
    {θ : ℝ} (hθ : 1 < θ) :
    ∃ δ > 0, ∀ᶠ R : ℝ in atTop, ∀ X : Plinth r.v k,
      (y k).Accepts X.reading (r.s0.side f.col) → X.Faint U n Ω →
      ‖X.base‖ ≤ δ * R →
      r.Stores U n hood width f R (θ*R) X := by
  let s := r.s0.side f.col
  let c := (r.v0.quake k).toll
  have hk : k ∈ A.slots := Finset.mem_image.mpr ⟨f, Badges.mem_atSlot.mp hf⟩
  have hn := hv.native_speed hf
  have hcone : (y k).Clear (fun _ => s) p 0 (r.walk f) := hn.spreadAxes
  obtain ⟨g,hg,hg'⟩ := hcone.exists_gt
  obtain ⟨d,hd,hw⟩ := hw
  have hθ' := sub_pos.mpr hθ
  have ht : 0 < θ := zero_lt_one.trans hθ
  let δ := d * (θ-1) * g / 2
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop c),
    (tendsto_id.const_mul_atTop (by positivity : 0 < d*θ*g)).eventually
      (eventually_ge_atTop (p*c))]
    with R hR hc hcg X hacc hX hbase
  obtain ⟨x,hx,hΩ⟩ := hX
  obtain ⟨m,hm,haddr,hspan⟩ := ff x
  refine ⟨m,?_⟩
  filter_upwards [hv.toll hk,hw,hx] with i htoll hi hx
  obtain ⟨L,hL,he,hL'⟩ := hx
  let q := (r.v i).quake k
  let P : SeedPatch q s := ⟨L.center.loupe (fun _ => s), X.mask⟩
  have hs : P.Snug n m (hood m) :=
    ⟨hL',fun a ha => show L.addr a ∈ _ by
      rw [Quake.Loupe.addr,he]; exact haddr a (hΩ ha),
      fun a ha b hb => hspan a (hΩ ha) b (hΩ hb)⟩
  refine ⟨P,rfl,hs,?_⟩
  rintro y ⟨hy,hlabel⟩
  have hi' := hd.trans_le hi
  let u := width i * (θ * R)
  have hu : 0 < u := by unfold u; positivity
  constructor
  · refine ⟨?_, (Quake.Anvil.ahead q).tether htoll ?_ hy
      (fun t => (hL' t).weaken (by exact_mod_cast hm))⟩
    · obtain ⟨a,ha,h⟩ := hlabel
      rw [← h]; exact hs.addr a ha
    · refine (hg'.smul hu).mono_margin (hcg.trans ?_)
      unfold u
      calc
        d * θ * g * R = d * (θ * R) * g := by ring
        _ ≤ width i * (θ * R) * g := by gcongr
  · refine ⟨L,hL,q.compress s hn hacc hu htoll ?_ L hy,hlabel⟩
    intro j
    change X.base j + width i * (R * r.walk f j) + c ≤ u * r.walk f j
    have hbase' := (le_abs_self (X.base j)).trans ((norm_le_pi_norm X.base j).trans hbase)
    have hj := (hg'.pos j).le
    change c ≤ δ * R at hc
    calc
      _ ≤ δ * R + width i * (R * r.walk f j) + δ * R := by gcongr
      _ = width i * (R * r.walk f j) + d * (θ-1) * g * R := by unfold δ; ring
      _ ≤ width i * (R * r.walk f j) + width i * (θ-1) * r.walk f j * R := by gcongr
      _ = _ := by unfold u; ring

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
