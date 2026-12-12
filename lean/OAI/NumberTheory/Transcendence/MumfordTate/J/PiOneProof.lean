module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.PiOneSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverSpec
import OAI.NumberTheory.Transcendence.MumfordTate.J.GeomMaximal
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverBasic
import OAI.NumberTheory.Transcendence.Groups.Root.Frame
import OAI.NumberTheory.Transcendence.Groups.Root.Hodge
import OAI.NumberTheory.Transcendence.Groups.Group.Descent

/-!
# Lattice coverage

Apply `Root.PiTheory` and geometric maximality (`GeomMaximal`).
For converse criterion, an isogeny giving D is dominated by
a maximal cover and the kernels have same cardinality.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

namespace LatticeProof

open Matrix Groups Function

variable {n : Type} [DecidableEq n] [Fintype n]
variable {G : Subgroup (GL n ℂ)} {μ : ℂˣ → GL n ℂ}
variable {m : Type} [DecidableEq m] [Fintype m]
variable {H : Subgroup (GL m ℂ)} {p : H →* G}

lemma range_sub (hs : Surjective p) : (G.subtype.comp p).range = G := by
  rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr hs,
    ← MonoidHom.range_eq_map,Subgroup.range_subtype]

lemma ker_sub (p : H →* G) : (G.subtype.comp p).ker = p.ker :=
  by
    ext x
    exact ⟨fun hx => (Subtype.ext hx : p x = 1),
      fun hx => congrArg Subtype.val (hx : p x = 1)⟩

lemma hodge (hp : RationalCover p) (hl : Root.Lifts p μ) :
    HodgeCover G μ (G.subtype.comp p) where
  source := hp.closed
  source_rat := hp.defined
  connected := hp.connected
  regular := hp.regular.subtype_val
  rational := hp.rational
  surjects := range_sub hp.surjective
  ker_finite := by rw [ker_sub]; exact hp.finite
  lifts := hl
  central z hz y := by
    rw [ker_sub] at hz
    have he : p z = 1 := hz
    have h := eq_of_same_lift p hp.finite hp.connected.univ_subgroup
      (regular_const.mul regular_id' : Regular (fun y => z * y))
      (regular_id'.mul regular_const : Regular (fun y => y * z))
      (by simp [he]) 1 (by simp)
    exact congrFun h y

lemma rational_cover (h : HodgeCover G μ (G.subtype.comp p)) :
    RationalCover p where
  closed := h.source
  connected := h.connected
  regular := h.regular.subtype_mk _
  surjective y := by
    obtain ⟨x,hx⟩ : y.val ∈ (G.subtype.comp p).range := h.surjects.symm ▸ y.prop
    exact ⟨x,Subtype.ext hx⟩
  finite := by rw [← ker_sub]; exact h.ker_finite
  defined := h.source_rat
  rational := h.rational

lemma restrict {π : H →* GL n ℂ} (h : HodgeCover G μ π) :
    ∃ p : H →* G, G.subtype.comp p = π :=
  ⟨π.codRestrict G (fun x => h.surjects ▸ ⟨x,rfl⟩),rfl⟩

lemma max_of_size (hp : HodgeCover G μ (G.subtype.comp p))
    {k : Type} [DecidableEq k] [Fintype k]
    {L : Subgroup (GL k ℂ)} {q : L →* G}
    (hq : MaxHodgeCover G μ (G.subtype.comp q))
    (e : q.ker ≃ p.ker) : MaxHodgeCover G μ (G.subtype.comp p) := by
  obtain ⟨f,hr,-,hs,hf,-⟩ := hq.dominates _ hp
  have he y : p (f y) = q y := Subtype.ext (hf y)
  have hi : Injective f := by
    let φ : q.ker → p.ker := fun x => ⟨f x,(he x).trans x.prop⟩
    have := (rational_cover hq.toHodgeCover).finite
    have hi : Injective φ := by
      rw [Finite.injective_iff_surjective_of_equiv e]
      rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨⟨x,(he x).symm.trans hy⟩,rfl⟩
    rw [injective_iff_map_eq_one f]
    intro x hx
    have hx' : q x = 1 := by rw [← he, hx, map_one]
    have : (⟨x,hx'⟩ : q.ker) = 1 := hi (Subtype.ext (hx.trans (map_one f).symm))
    exact congrArg Subtype.val this
  let E := MulEquiv.ofBijective f ⟨hi,hs⟩
  have := hp.source.affine_subgroup
  have := hq.source.affine_subgroup
  have hr' : Regular E := hr
  refine hp.maximal_of_exists (fun π h => ?_)
  obtain ⟨g,hg,-,-,he',-⟩ := hq.dominates π h
  exact ⟨g.comp E.symm.toMonoidHom,hg.comp hr'.symm_mulEquiv,fun y =>
    (he' _).trans ((hf _).symm.trans (congrArg _ (E.apply_symm_apply y)))⟩

lemma dominates (h : GeoHodge G μ (G.subtype.comp p)) : Root.Dominates p μ := by
  intro k _ _ J q hq hl
  have := hq.closed.affine_subgroup
  obtain ⟨f,hf,he⟩ := h.universal hq.connected.univ_subgroup _
    hq.regular.subtype_val (range_sub hq.surjective) (by rw [ker_sub]; exact hq.finite) hl
  exact ⟨f,hf,fun y => Subtype.ext (he y)⟩

variable [Root.PiTheory] [MaximalCoverTheory]

lemma exact_prop (hg : Root.Generates G μ)
    (h : MaxHodgeCover G μ (G.subtype.comp p))
    (F : Root.Frame G) : F.Exact p μ := by
  have hp := rational_cover h.toHodgeCover
  obtain ⟨_,_,_,h'⟩ := exists_geo hg.cochar.regular_hom hg.eq
  exact Root.RootBridge.exact F _ hp.toIsogeny hg hp.defined hp.rational h.lifts
    (dominates (h.geo_of h'))

lemma exists_cover (hg : Root.Generates G μ) :
    ∃ (d : ℕ) (L : Subgroup (GL (Fin d) ℂ)) (q : L →* G),
    MaxHodgeCover G μ (G.subtype.comp q) := by
  obtain ⟨d,L,π,h⟩ := exists_geo hg.cochar.regular_hom hg.eq
  obtain ⟨q,rfl⟩ := restrict h.toHodgeCover
  exact ⟨d,L,q,h.maximal⟩

lemma coverage (hg : Root.Generates G μ) :
    PiCoverage G μ where
  frame := Root.RootBasics.frame hg.closed hg.connected
  existsCover := by
    obtain ⟨_,_,_,h⟩ := exists_cover hg
    exact ⟨_,_,_,h⟩
  exact h F := by
    obtain ⟨p,rfl⟩ := restrict h.toHodgeCover
    exact ⟨p,rfl,rational_cover h.toHodgeCover,exact_prop hg h F⟩
  criterion hp F E f hf := by
    obtain ⟨un,h⟩ := (Root.PiTheory.properties F).isogeny hp.toIsogeny E
    constructor
    · intro hm
      obtain ⟨g,-,he,hg'⟩ := (exact_prop hg hm F).pi_map E
      exact un.unique hg' hf ▸ he
    intro he
    obtain ⟨-,hequiv,hcrit⟩ := h f hf
    rw [he] at hequiv hcrit
    obtain ⟨e⟩ := hequiv
    obtain ⟨x,hx⟩ := F.exists_class hg.cochar
    obtain ⟨_,_,q,hq⟩ := exists_cover hg
    obtain ⟨e'⟩ := (exact_prop hg hq F).kernel
    exact max_of_size (hodge hp ((hcrit _ _ hx).mpr
      (AddSubgroup.subset_closure ⟨.refl ℂ, by simpa [Root.twisted]⟩)))
      hq (e'.symm.trans e).toEquiv
  maximal F := by
    obtain ⟨_,_,_,hq⟩ := exists_cover hg
    rw [hq.hodgeMaximal_iff, (exact_prop hg hq F).pi_iff]
    exact ⟨fun h _ _ he => h (congrArg Subtype.val he), fun h => Subtype.val_injective.comp h⟩
  finite F := (Root.RootBasics.basic F).finite hg

end LatticeProof

open Groups in
public theorem PiCoverageTheory.assemblyStep
    [Root.PiTheory] [MaximalCoverTheory] : PiCoverageTheory where
  general := LatticeProof.coverage
  mhs hx := LatticeProof.coverage hx.generates

end OAI.NumberTheory.Transcendence.MumfordTate.J
