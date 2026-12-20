module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Puff
public import OAI.NumberTheory.RankCircuits.LT.CFT.Mint

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    {t : Flight K L} {S : Parcel} {b : Breath L S}
    {σ : Mark t b} {θ : Ide K →* Mint t b σ}
    [Gust] [Ells]

lemma Strike.size (h : Strike t b σ θ) : Nat.card (b.Mint (rotor t) σ) = Nat.card (rotor t) := by
  have m : ∀ᶠ p in cofinite, ∀ v : Spot K (some p), t.Split v → θ v.P = 1 :=
    Eventually.of_forall fun p v s => by
      obtain ⟨w,u⟩ := Spot.under_surjective t.i v
      simpa [t.NAU_P u, Flight.stretch,s] using h.norm w.P
  obtain ⟨f,e⟩ := upper (A:=Mint t b σ) t θ h.nh h.prin m h.onto
  have : Finite (b.Mint (rotor t) σ) := f
  exact (b.sharp 1 (rotor t) σ (g:=motor t) rfl h.surj
    (by rw [rotor_card]; exact e)).1

lemma Strike.hasse_here (h : Strike t b σ θ) (c : ClearSky L S) :
    ∀ᶠ x : Kˣ in comap Ade.diagU (head S),
      ∀ y, t.NAU y = Ade.diagU x → ∃ a, t.NU a = x := by
  filter_upwards [h.near] with x hx y e
  obtain ⟨m,z⟩ := hx
  have ink : b.ink (plate t b x m).val = tracks.sweep (rotor t) (lay S (bill y)) := by
    rw [← norm_tail t c y,e,bill_diag,c.fly_div]
    rfl
  have : Finite (b.Mint (rotor t) σ) :=
    Nat.finite_of_card_ne_zero (by rw [h.size,rotor_card]; exact t.prime.ne_zero)
  obtain ⟨a,ea⟩ := b.sharp_sweep (rotor t) σ (g:=motor t) rfl
    h.surj h.size.le (plate t b x m) z ⟨_,ink.symm⟩
  exact sweep_made t b x ⟨a,congrArg Subtype.val ea⟩

lemma Strike.hasse (h : Strike t b σ θ) (c : ClearSky L S)
    (x : Kˣ) (y) (e : t.NAU y = Ade.diagU x) :
    ∃ a, t.NU a = x := by
  obtain ⟨U,u,H⟩ := h.hasse_here c
  obtain ⟨z,k⟩ := adjust ((head_norm t).eventually (eventually_mem_set.mpr u)) y
  have ee : t.NAU (y * Ade.diagU z) = Ade.diagU (x * t.NU z) := by
    rw [map_mul,e,NAU_diag,map_mul]
  obtain ⟨a,ea⟩ := H (show Ade.diagU (x * t.NU z) ∈ U by rwa [← ee]) _ ee
  exact ⟨a/z,by rw [map_div,ea,mul_div_cancel_right]⟩

lemma Strike.character (h : Strike t b σ θ) :
    ∃ χ : Ide K →* ℂ,
      Continuous χ ∧
      (∀ a, χ (Ade.diagU a) = 1) ∧
      (∀ y, χ (t.NAU y) = 1) ∧
      (∀ x, χ x ^ t.d = 1) ∧
      ∃ x, χ x ≠ 1 := by
  have e : Nat.card (Mint t b σ) = t.d := h.size.trans (rotor_card t)
  have p : (Nat.card (Mint t b σ)).Prime := e.symm ▸ t.prime
  obtain ⟨ι,i⟩ := prime_inj p
  refine ⟨ι.comp θ, continuous_of_continuousAt_one _ ?_,
    fun a => by rw [MonoidHom.comp_apply,h.prin,map_one],
    fun y => by rw [MonoidHom.comp_apply,h.norm,map_one],
    fun x => by rw [MonoidHom.comp_apply,← map_pow,←e,pow_card_eq_one' (x:=θ x),map_one], ?_⟩
  · rw [ContinuousAt,map_one]
    exact tendsto_const_nhds.congr' (h.nh.mono fun x m => by
      rw [MonoidHom.comp_apply,m,map_one])
  · have := Nat.finite_of_card_ne_zero p.ne_zero
    have := Finite.one_lt_card_iff_nontrivial.mp p.one_lt
    obtain ⟨a,hne⟩ := exists_ne (1 : Mint t b σ)
    obtain ⟨x,rfl⟩ := h.onto a
    exact ⟨x, fun e => hne (i (by rw [map_one]; exact e))⟩

omit [Ells] in
lemma ready (fl : Flag t) :
    ∃ S, ClearSky L S ∧
      ∃ (b : Breath L S), ∃ σ θ, Strike t b σ θ := by
  obtain ⟨S,c,m⟩ := ((late_clear L).and
    (eventually_ge_atTop ({⟨2,Nat.prime_two⟩} : Parcel))).exists
  obtain ⟨b,_⟩ := breath_exists L (S:=S) ⟨_,m (Finset.mem_singleton_self _)⟩ zero_lt_one
  exact ⟨S,c,b,strike t b c fl⟩
