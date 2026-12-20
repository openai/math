module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Scout
public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Dirichlet
public import OAI.NumberTheory.RankCircuits.LT.CFT.Double

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    {M : Type} [Field M] [NumberField M]
    (t : Flight K L)
    [Gust] [Ells]
    {A : Type*} [CommGroup A]

lemma cap (i : K →+* M) (tc : AllComplex M) (θ : Ide M →* A)
    (nh : ∀ᶠ x in 𝓝 1, θ x = 1)
    (prin : ∀ a, θ (Ade.diagU a) = 1)
    (split : ∀ᶠ p in cofinite, ∀ v : Spot M (some p), t.Split (v.under i) → θ v.P = 1) :
    Nonempty (θ.range ↪ rotor t) := by
  obtain ⟨χ,s,ch,cpr,cs,detect⟩ := scanner t i tc
  have incl (x) (h : χ x = 1) : θ x = 1 := by
    obtain ⟨p, ⟨v,d,a,z,y,⟨hy,cy⟩,e⟩,sp,det⟩ := ((dirichlet tc x _ (show
      {y | θ y = 1 ∧ χ y = 1} ∈ 𝓝 1 from nh.and ch)).and_eventually
      (split.and detect)).exists
    have c := cpr a
    rw [e,map_mul,map_mul,map_mul,h,cy,arch_one tc χ ch,
      mul_one,mul_one,mul_one] at c
    have q := prin a
    rw [e,map_mul,map_mul,map_mul,hy,arch_one tc θ nh,sp v (det v d c),
      mul_one,mul_one,one_mul] at q
    exact q
  choose x hx using fun a : θ.range => a.prop
  choose g hg using fun a => cs (Set.mem_range_self (x a))
  refine ⟨⟨g, fun a b e => Subtype.ext ?_⟩⟩
  rw [←hx, ←hx, ← div_eq_one, ←map_div]
  apply incl
  rw [div_eq_mul_inv,map_mul, ← hg,e,hg, ← map_mul,mul_inv_cancel,map_one]

omit [Gust] [Ells] in
lemma NAU_diag (x : Lˣ) :
    t.NAU (Ade.diagU x) = Ade.diagU (t.NU x) :=
  Units.ext (Ade.normMap_diag ..)

omit [Gust] [Ells] in
lemma NAU_tip : Tendsto t.NAU (𝓝 1) (𝓝 1) := by
  have h : Continuous t.NAU :=
    Units.continuous_map (Ade.continuous_normMap _)
  simpa only [map_one] using h.tendsto 1

variable (θ : Ide K →* A)
    (nh : ∀ᶠ x in 𝓝 1, θ x = 1)
    (prin : ∀ a, θ (Ade.diagU a) = 1)
    (split : ∀ᶠ p in cofinite, ∀ v : Spot K (some p), t.Split v → θ v.P = 1)
include nh prin split

lemma cases_cap (S : Parcel) :
    ∃ H : Subgroup A, Nonempty (H ↪ rotor t) ∧
      ∀ p ∈ S, ∀ v : Spot K (some p), θ v.P ∈ H := by
  by_cases tc : AllComplex K
  · exact ⟨θ.range, cap t (RingHom.id K) tc θ nh prin (by simpa only [Spot.under_id] using split),
      fun _ _ _ => ⟨_,rfl⟩⟩
  obtain ⟨M,_,_,u,c,s⟩ := double tc S
  refine ⟨(θ.comp u.NAU).range,
    cap t u.i c _ ((NAU_tip u).eventually nh)
      (fun a => by rw [MonoidHom.comp_apply, NAU_diag, prin]) ?_, ?_⟩
  · filter_upwards [split] with p hp v hv
    rw [MonoidHom.comp_apply, u.NAU_P rfl, map_pow, hp _ hv, one_pow]
  · intro p hp v
    obtain ⟨w,h⟩ := Spot.under_surjective u.i v
    exact ⟨w.P, by rw [MonoidHom.comp_apply,u.NAU_P h,Flight.stretch,ite_eq_left (s p hp v),pow_one]⟩

lemma upper (onto : Function.Surjective θ) :
    Finite A ∧ Nat.card A ≤ t.d := by
  choose H h m using cases_cap t θ nh prin split
  let J : Subgroup A :=
    { carrier := {a | ∀ᶠ S in atTop, a ∈ H S}
      one_mem' := Eventually.of_forall (fun S => (H S).one_mem)
      mul_mem' := fun {_ _} x y => ((show ∀ᶠ S in atTop, _ from x).and y).mono
        (fun S a => (H S).mul_mem a.1 a.2)
      inv_mem' := fun {_} x => (show ∀ᶠ S in atTop, _ from x).mono
        (fun S a => (H S).inv_mem a) }
  have all (a) : ∀ᶠ S in atTop, a ∈ H S := by
    obtain ⟨x,rfl⟩ := onto a
    refine sweep_all (J.comap θ) (nh.mono fun x hx => ?_)
      (fun y => ?_) (Eventually.of_forall ?_) x
    · rw [Subgroup.mem_comap,hx]; exact J.one_mem
    · rw [Subgroup.mem_comap,prin]; exact J.one_mem
    · exact fun p v => (eventually_ge_atTop ({p} : Parcel)).mono
        (fun S s => m _ _ (s (by simp)) _)
  have le (u : Finset A) : u.card ≤ t.d := by
    obtain ⟨S,e⟩ := ((eventually_all_finset u).mpr (fun a _ => all a)).exists
    let f : u ↪ H S := ⟨fun a => ⟨_,e a.val a.prop⟩,
      fun _ _ e => Subtype.ext (congrArg (fun a : H S => a.val) e)⟩
    rw [show u.card = Nat.card u by simp, ← rotor_card t]
    exact Nat.card_le_card_of_injective _ (f.trans (h S).some).injective
  rcases finite_or_infinite A with hfin | inf
  · let := Fintype.ofFinite A
    exact ⟨hfin, by simpa [Nat.card_eq_fintype_card] using le Finset.univ⟩
  · obtain ⟨s,h⟩ := Infinite.exists_subset_card_eq A (t.d+1)
    exact (Nat.not_succ_le_self _ (h ▸ le s)).elim
