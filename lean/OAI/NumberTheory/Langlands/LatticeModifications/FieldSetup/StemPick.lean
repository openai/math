module
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stem
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Choosing a fixed stem during a lag

Use the limit of the desired labels to pose a request. We pay a small
local shift and archimedean adjustment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open MGL Tori Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

instance : Nonempty S.Stem := ⟨⟨MGL.toAuto 1, 1, 1⟩⟩

namespace Scope

variable {p : Nat.Primes} (l : S.Scope p) [HaveLocale]

def Glove (m : ℕ) (K : Set S.Dot) : Prop :=
  ∃ U ∈ 𝓝 (1 : l.J),
    ∀ d ∈ S.levels m, ∀ j ∈ U, ∀ v, l.view d (1,j,v) ∈ K

lemma glove (m : ℕ) : ∃ K, IsCompact K ∧ l.Glove m K := by
  let := l.action
  let := l.geometry_OK.compact
  obtain ⟨U,hU,c⟩ := exists_compact_mem_nhds (1 : l.J)
  exact ⟨_, ((S.levels.isCompact m).prod (isCompact_singleton.prod
    (hU.prod isCompact_univ))).image l.geometry_OK.continuous,
    U,c,fun d hd j hj v => ⟨(d,1,j,v),⟨hd,rfl,hj,Set.mem_univ _⟩,rfl⟩⟩

variable {l} {I : Type} {U : UFrame I}

omit [HaveLocale] in
private lemma find_limit {X : Type} [TopologicalSpace X] {K : Set X} (h : IsCompact K)
    {x : I → X} (hx : ∀ᶠ i in U.f, x i ∈ K) : ∃ y ∈ K, Tendsto x U.f (𝓝 y) :=
  h.ultrafilter_le_nhds (U.ultra.map x) (le_principal_iff.mpr hx)

omit [HaveLocale] in
private lemma find_fixed {X : Type} {K : Set X} (h : K.Finite) {x : I → X}
    (hx : ∀ᶠ i in U.f, x i ∈ K) : ∃ y, ∀ᶠ i in U.f, x i = y := by
  let : TopologicalSpace X := ⊥
  let : DiscreteTopology X := ⟨rfl⟩
  obtain ⟨y,_,hy⟩ := find_limit h.isCompact hx
  exact ⟨_,hy.eventually ((isOpen_discrete {y}).mem_nhds rfl)⟩


lemma Glove.pick {m} {K} (h : l.Glove m K) {P : S.Dot → Prop}
    (hits : ∀ d ∈ S.levels m, ∀ U ∈ 𝓝 (1 : l.J),
      ∃ j ∈ U, ∃ v, P (l.view d (1,j,v)))
    {e : I → S.Dot} (he : ∀ᶠ i in U.f, e i ∈ S.levels m)
    {list} {B : I → Stave S.aux ℤ} (f : Set.Finite list) (b : ∀ᶠ i in U.f, B i ∈ list)
    {A : Badges} {R : Badge → Set (Offset S.n F)}
    (hR : ∀ b ∈ A, IsCompact (R b)) {o : I → Badge → Offset S.n F}
    (ho : ∀ᶠ i in U.f, ∀ b ∈ A, o i b ∈ R b)
    {V W} (j : V ∈ 𝓝 (1 : l.J)) (g : W ∈ 𝓝 (1 : Offset S.n F)) :
    ∃ s : S.Stem, s.d ∈ K ∧ P s.d ∧ (∀ b ∈ A, s.offset b ∈ R b) ∧
      ∀ᶠ i in U.f, B i = s.aux ∧ ∃ w : l.Window,
        s.d = l.view (e i) w ∧ w.2.1 ∈ V ∧
          ∀ b ∈ A, (o i b)⁻¹ * w.1 * s.offset b ∈ W := by
  let := l.action
  obtain ⟨z,hz,t⟩ := find_limit (S.levels.isCompact m) he
  obtain ⟨a,ha⟩ := find_fixed f b
  obtain ⟨M,hM,HK⟩ := h
  obtain ⟨k,⟨km,kv⟩,v,hd⟩ := hits z hz _ (inter_mem hM
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr j)))
  let f : l.Window := (1,k,v)
  have hr b (hb : b ∈ A) := find_limit (hR _ hb) (ho.mono fun _ hi => hi _ hb)
  choose! u hu tu using hr
  refine ⟨⟨_,a,u⟩,HK z hz k km v,hd,hu,?_⟩
  have to' : Tendsto (fun i => fun b : A => o i b) U.f (𝓝 (fun b : A => u b)) :=
    tendsto_pi_nhds.mpr fun b => tu b b.property
  let E := l.Window × (A → Offset S.n F)
  let p : E := (1,fun b => u b)
  have ee : ∀ᶠ x in 𝓝 p, (x.1⁻¹ * f).2.1 ∈ V ∧
      ∀ b : A, (x.2 b)⁻¹ * (x.1⁻¹ * f).1 * u b ∈ W := by
    apply Eventually.and
    · have e : Continuous (fun x : E => x.1.2.1⁻¹ * k) := by unfold E; fun_prop
      apply (e.tendsto p).eventually
      simpa [p] using mem_interior_iff_mem_nhds.mp kv
    · apply eventually_all.mpr
      intro b
      have e : Continuous (fun x : E => (x.2 b)⁻¹ * (x.1.1⁻¹ * 1) * u b) := by unfold E; fun_prop
      apply (e.tendsto p).eventually
      simpa [p] using g
  have him := ((l.geometry_OK.openMap z).prodMap IsOpenMap.id).image_mem_nhds ee
  simp only [p,Prod.map_apply,l.geometry_OK.view_one,id_eq] at him
  filter_upwards [ha,(t.prodMk_nhds to').eventually him] with i ha hx
  obtain ⟨⟨w,x⟩,⟨j,g⟩,e⟩ := hx
  obtain ⟨d,rfl⟩ := Prod.mk.inj e
  refine ⟨ha,w⁻¹ * f,?_,j,fun b hb => g ⟨b,hb⟩⟩
  change l.geometry.view z f = l.geometry.view _ _
  rw [← d,l.geometry_OK.act,mul_inv_cancel_left]
