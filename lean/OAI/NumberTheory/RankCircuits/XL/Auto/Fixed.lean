module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Truncate

/-!
# Smooth actions and levels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

/-- Open stabilizers. -/
class AdSmooth (X : Type*) [MulAction GA X] : Prop where
  smooth (x : X) : ∀ᶠ g : GA in 𝓝 1, g • x = x

section

variable {X Y : Type*} [MulAction GA X] [MulAction GA Y]

lemma AdSmooth.eventually [AdSmooth X] (x : X) (g : GA) :
    ∀ᶠ h in 𝓝 g, h • x = g • x := by
  have t : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_id'.tendsto g).const_mul g⁻¹
  filter_upwards [t.eventually (AdSmooth.smooth x)] with h e
  rwa [mul_smul, inv_smul_eq_iff] at e

lemma AdSmooth.isOpen [AdSmooth X] (x : X) :
    IsOpen (MulAction.stabilizer GA x : Set GA) :=
  Subgroup.isOpen_of_mem_nhds _ (AdSmooth.smooth x)

lemma AdSmooth.of_injective [AdSmooth Y] (f : X → Y)
    (hf : ∀ (g : GA) x, f (g • x) = g • f x) (hi : Function.Injective f) :
    AdSmooth X where
  smooth x := by
    filter_upwards [AdSmooth.smooth (f x)] with g e
    exact hi ((hf g x).trans e)

/-- Fixed at q by a local subgroup. -/
def Stable (q : Primes) (U : Subgroup (Kq q)) (x : X) : Prop :=
  ∀ k ∈ U, hereK q k • x = x

/-- Spherical. -/
abbrev Sph (q : Primes) (x : X) : Prop := Stable q ⊤ x


/-- Fixed by a level, componentwise. -/
def Fixed (L : Level) (x : X) : Prop :=
  ∀ q, Stable q (L q) x

/-- Trivial central character. -/
def Centered (x : X) : Prop :=
  ∀ g ∈ Subgroup.center GA, g • x = x

variable {q : Primes} {U V : Subgroup (Kq q)} {L M : Level} {x : X}

lemma Stable.mono (h : Stable q U x) (v : V ≤ U) : Stable q V x :=
  fun _ hk => h _ (v hk)

lemma Sph.stable (h : Sph q x) (V : Subgroup (Kq q)) : Stable q V x := h.mono le_top

lemma Sph.eq (h : Sph q x) (k : Kq q) : hereK q k • x = x := h _ (Subgroup.mem_top _)

lemma Fixed.mono (h : Fixed L x) (v : M ≤ L) : Fixed M x :=
  fun q => (h q).mono (v q)

lemma Fixed.stable (h : Fixed L x) (q : Primes) : Stable q (L q) x := h q

lemma Fixed.sph (h : Fixed L x) (e : L q = ⊤) : Sph q x :=
  (h q).mono e.ge

lemma fixed_set_iff :
    Fixed (L.set q U) x ↔ Stable q U x ∧ ∀ l, l ≠ q → Stable l (L l) x := by
  constructor
  · intro h
    exact ⟨by simpa using h q, fun l n => by simpa [n] using h l⟩
  · rintro ⟨a,b⟩ l
    rcases eq_or_ne l q with rfl|n
    · simpa
    · simpa [n] using b l n

lemma Fixed.set (h : Fixed L x) (v : Stable q U x) : Fixed (L.set q U) x :=
  fixed_set_iff.mpr ⟨v,fun l _ => h l⟩

lemma Fixed.eq [AdSmooth X] (h : Fixed L x) {g : GA} (hg : g ∈ L.ga) :
    g • x = x := by
  change g ∈ MulAction.stabilizer GA x
  apply GA.mem_of_components (Subgroup.isClosed_of_isOpen _ (AdSmooth.isOpen x))
  intro q
  obtain ⟨k,hk,e⟩ := (Level.mem_ga_iff ..).mp hg q
  rw [← e, hereG_kin]
  exact h q k hk

lemma Fixed.eq_ig [AdSmooth X] (h : Fixed L x) {k : KA} (hk : k ∈ L.ka) :
    ig k • x = x := h.eq ((Level.ig_mem_ga ..).mpr hk)

lemma Fixed.of_eq (h : ∀ g ∈ L.ga, g • x = x) : Fixed L x :=
  fun _ _ hk => h _ ((Level.hereK_mem_ga ..).mpr hk)

lemma Fixed.of_eq_ig (h : ∀ k ∈ L.ka, ig k • x = x) : Fixed L x :=
  Fixed.of_eq (by rintro _ ⟨_,hk,rfl⟩; exact h _ hk)

lemma fixed_iff [AdSmooth X] :
    Fixed L x ↔ ∀ g ∈ L.ga, g • x = x :=
  ⟨fun h _ => h.eq, Fixed.of_eq⟩

lemma exists_fixed_full [AdSmooth X] (x : X) :
    ∃ N, N ≠ 0 ∧ Fixed (Level.full N) x := by
  obtain ⟨N,h,e⟩ := Level.full_basis_ga.eventually_iff.mp (AdSmooth.smooth x)
  exact ⟨N,h,Fixed.of_eq (fun _ hg => e hg)⟩

lemma eventually_sph [AdSmooth X] (x : X) : ∀ᶠ q in cofinite, Sph q x := by
  obtain ⟨N,_,h⟩ := exists_fixed_full x
  exact (Level.good_full N).eventually_top.mono fun _ => h.sph

lemma Stable.eq_hereG (h : Stable q U x) {g : Gq q}
    (hg : g ∈ U.map (kin q)) : hereG q g • x = x := by
  obtain ⟨k,hk,rfl⟩ := hg
  exact h k hk

lemma Stable.sup (hu : Stable q U x) (hv : Stable q V x) :
    Stable q (U ⊔ V) x := by
  change U ⊔ V ≤ (MulAction.stabilizer GA x).comap (hereK q)
  exact sup_le (fun _ => hu _) (fun _ => hv _)

lemma Centered.stable_center (c : Centered x) (q : Primes) :
    Stable q (Subgroup.center _) x :=
  fun _ hk => c _ (hereK_mem_center _ hk)

lemma Fixed.plus (h : Fixed L x) (c : Centered x) : Fixed L.plus x :=
  fun q => (h q).sup (c.stable_center q)

lemma Centered.shift (h : Centered x) (g : GA) : Centered (g • x) := by
  intro z hz
  rw [← mul_smul, ← (Subgroup.mem_center_iff.mp hz g), mul_smul, h z hz]

lemma Stable.map_local (h : Stable q U x)
    (f : X → Y)
    (hf : ∀ k ∈ U, f (hereK q k • x) = hereK q k • f x) :
    Stable q U (f x) := by
  intro k hk
  rw [← hf _ hk, h _ hk]

lemma Stable.map (h : Stable q U x)
    (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t) :
    Stable q U (f x) := h.map_local _ (fun _ _ => hf ..)

lemma Fixed.map (h : Fixed L x)
    (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t) :
    Fixed L (f x) := fun q => (h q).map f hf

lemma Centered.map (h : Centered x)
    (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t) :
    Centered (f x) := by
  intro g hg
  rw [← hf, h _ hg]

lemma stable_map_iff (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t)
    (hi : Function.Injective f) :
    Stable q U (f x) ↔ Stable q U x :=
  ⟨fun h _ hk => hi ((hf ..).trans (h _ hk)), fun h => h.map _ hf⟩

lemma fixed_map_iff (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t)
    (hi : Function.Injective f) :
    Fixed L (f x) ↔ Fixed L x :=
  forall_congr' fun _ => stable_map_iff f hf hi

lemma centered_map_iff (f : X → Y) (hf : ∀ (g : GA) t, f (g • t) = g • f t)
    (hi : Function.Injective f) :
    Centered (f x) ↔ Centered x :=
  ⟨fun h _ hg => hi ((hf ..).trans (h _ hg)), fun h => h.map _ hf⟩

lemma Stable.shift (h : Stable q U x) (g : GA)
    (hg : ∀ k ∈ V, (evG q g)⁻¹ * kin q k * evG q g ∈ U.map (kin q)) :
    Stable q V (g • x) := by
  intro k hk
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul]
  have e := conjugate_hereG q g⁻¹ (kin q k)
  rw [hereG_kin, map_inv, inv_inv, inv_inv] at e
  rw [e]
  exact h.eq_hereG (hg _ hk)

lemma Stable.shift_of_one (h : Stable q U x) {g : GA} (hg : evG q g = 1) :
    Stable q U (g • x) :=
  h.shift _ (by
    intro k hk
    rw [hg, inv_one, one_mul, mul_one]
    exact ⟨_,hk,rfl⟩)

lemma Stable.away (h : Stable q U x) {l : Primes} (n : q ≠ l) (g : Gq l) :
    Stable q U (hereG l g • x) := h.shift_of_one (evG_hereG_ne n _)

lemma Stable.shift_ig (h : Stable q U x) (a : KA)
    (ha : ∀ k ∈ V, (a q)⁻¹ * k * a q ∈ U) :
    Stable q V (ig a • x) :=
  h.shift _ (fun _ hk => ⟨_,ha _ hk,by simp⟩)

lemma Fixed.shift_ig (h : Fixed L x) (a : KA)
    (ha : ∀ q k, k ∈ M q → (a q)⁻¹ * k * a q ∈ L q) :
    Fixed M (ig a • x) := fun q => (h q).shift_ig a (ha q)

lemma Fixed.shift_full {N : ℕ} (h : Fixed (Level.full N) x) (k : KA) :
    Fixed (Level.full N) (ig k • x) := by
  apply h.shift_ig
  intro q u hu
  simpa using Subgroup.Normal.conj_mem (inferInstanceAs (ball q _).Normal) u hu (k q)⁻¹

lemma Fixed.set_shift (h : Fixed L x) (g : Gq q)
    (v : Stable q U (hereG q g • x)) :
    Fixed (L.set q U) (hereG q g • x) :=
  fixed_set_iff.mpr ⟨v,fun l n => (h l).away n g⟩

end

end OAI.NumberTheory.RankCircuits.XL.Auto
