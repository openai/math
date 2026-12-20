module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Rotor
public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Law

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

lemma prime_inj {A : Type*} [Group A] (h : (Nat.card A).Prime) :
    ∃ ι : A →* ℂ, Function.Injective ι := by
  have : Fact (Nat.card A).Prime := ⟨h⟩
  have : NeZero (Nat.card A) := ⟨h.ne_zero⟩
  let e := mulEquivOfPrimeCardEq (G:=A) rfl
    (Complex.isPrimitiveRoot_exp _ h.ne_zero).card_rootsOfUnity
  exact ⟨(Units.coeHom _).comp ((rootsOfUnity _ ℂ).subtype.comp e.toMonoidHom),
    fun _ _ h => e.injective (Subtype.ext (Units.ext h))⟩

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    {M : Type} [Field M] [NumberField M]
    (t : Flight K L)
    (i : K →+* M)

/-- An idèle detector on a totally complex auxiliary field. -/
lemma scanner [Gust] [Ells] (tc : AllComplex M) :
    ∃ (χ : Ide M →* ℂ) (s : rotor t → ℂ),
      (∀ᶠ x in 𝓝 1, χ x = 1) ∧
      (∀ a, χ (Ade.diagU a) = 1) ∧
      Set.range χ ⊆ Set.range s ∧
      ∀ᶠ p in cofinite, ∀ v : Spot M (some p),
        v.deg = 1 → χ v.P = 1 → t.Split (v.under i) := by
  let a : Emb M := Classical.arbitrary _
  obtain ⟨b,hb⟩ := (a.comp i).extend t.i
  obtain ⟨q,r⟩ := report t b a.den.subtype (by
    rw [hb]
    exact fun g => congrArg (fun a : Emb M => a.comp i) g.prop)
  obtain ⟨e,inje⟩ := prime_inj (A:=rotor t) (by rw [rotor_card]; exact t.prime)
  have sub : Set.range (e.comp q) ⊆ Set.range e := by rintro _ ⟨x,rfl⟩; exact ⟨q x,rfl⟩
  have fin := (Set.finite_range e).subset sub
  obtain ⟨χ,c,s,pr,f⟩ := law a (e.comp q) (by
    apply continuous_of_continuousAt_one
    rw [ContinuousAt,map_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [(continuous_subtype_val.tendsto (1 : a.den)).eventually
      (b.den_open.eventually_mem (b.den.one_mem))] with g hg
    rw [MonoidHom.comp_apply,(r g).mpr hg,map_one]) fin tc
  refine ⟨χ,e,cold χ c (fin.subset s),pr,s.trans sub, ?_⟩
  filter_upwards [f,glassy L] with p fp gl v d h
  obtain ⟨g,eg⟩ := a.trans v.rep
  specialize fp g
  rw [show Spot.of (some p) (g • a) = v by rw [eg,v.of_rep]] at fp
  dsimp only at fp
  rw [d,h,pow_one] at fp
  obtain ⟨hg,eq⟩ := fp
  let w := Spot.of (some p) (g • b)
  have u : w.under t.i = v.under i := by
    rw [Spot.under_of,Emb.smul_comp,hb,← Emb.smul_comp,← Spot.under_of,eg,v.of_rep]
  have gw : fr p ∈ (g • b).den :=
    (b.den_smul ..).mpr ((r ⟨_,hg⟩).mp (inje (by rw [map_one]; exact eq.symm)))
  have one : w.deg = 1 := by
    rw [glass_deg w gl,Spot.prime_of]
    exact (gl.fixed _).mp gw
  by_contra ns
  rw [t.deg u, Flight.stretch, ite_eq_right ns, mul_eq_one] at one
  exact t.prime.ne_one one.2

lemma arch_connected (tc : AllComplex K) : ConnectedSpace (B K none)ˣ := by
  have conn (v : Spot K none) : ConnectedSpace v.Fˣ := by
    let e := v.cplx (tc v)
    refine Function.Surjective.connectedSpace
      (f:=Units.map e.symm.toRingHom.toMonoidHom) (fun x => ?_)
      (Units.continuous_map ?_)
    · exact ⟨Units.map e.toRingHom.toMonoidHom x,Units.ext (e.symm_apply_apply _)⟩
    · change Continuous e.symm
      rw [(v.cplx_isometry (tc v)).isEmbedding.continuous_iff]
      have : e ∘ e.symm = id := funext e.apply_symm_apply
      rw [this]; exact continuous_id
  let f (x : (v : Spot K none) → v.Fˣ) := ∏ v, Spot.postU v (x v)
  refine Function.Surjective.connectedSpace (f:=f) (fun y => ?_) ?_
  · refine ⟨fun v => v.readU y, Units.ext (B.ext_spot fun v => ?_)⟩
    unfold f
    change v.read ((Units.coeHom _) _) = _
    rw [map_prod,map_prod,Finset.prod_eq_single v]
    · exact v.read_post _
    · exact fun w _ h => Spot.read_post_of_ne h.symm _
    · simp
  · exact continuous_finsetProd _ (fun v _ =>
      (Units.continuous_map v.continuous_post).comp (continuous_apply v))

lemma arch_one (tc : AllComplex K) {A : Type*} [Monoid A] (θ : Ide K →* A)
    (nh : ∀ᶠ x in 𝓝 1, θ x = 1) (z : (B K none)ˣ) :
    θ (Ade.postU none z) = 1 := by
  have := arch_connected tc
  let H := (θ.comp (Ade.postU none)).ker
  have t : Continuous (Ade.postU none (K:=K)) := Units.continuous_map (Ade.continuous_post _)
  have u := t.tendsto 1
  rw [map_one] at u
  have op := H.isOpen_of_mem_nhds (u.eventually nh)
  have cl : IsClopen (H : Set (B K none)ˣ) := ⟨H.isClosed_of_isOpen op,op⟩
  have : z ∈ (H : Set (B K none)ˣ) := (cl.eq_univ ⟨_,H.one_mem⟩).symm ▸ trivial
  exact this
