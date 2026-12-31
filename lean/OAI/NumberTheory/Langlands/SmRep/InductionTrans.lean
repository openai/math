module

public import OAI.NumberTheory.Langlands.SmRep.InductionBasic

/-!
# Transitivity of induction

Compact induction is transitive assuming the outer subgroup maps by
a closed embedding.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open Set Topology

section
variable {L : Type} [Group L] [TopologicalSpace L]
variable [IsTopologicalGroup G] [IsTopologicalGroup H]

variable (π : SmRep L) (f : L →ₜ* H) (g : H →ₜ* G)

def indFlatten : ((π.ind f).ind g).Hom (π.ind (g.comp f)) where
  toFun v := π.mkInd (g.comp f) (fun x => π.evalInd f 1 ((π.ind f).evalInd g x v))
    (by
      intro l x
      change π.evalInd f 1 ((π.ind f).evalInd g (g (f l) * x) v) = _
      rw [evalInd_mul, evalInd_ρ, one_mul]
      simpa using π.evalInd_mul f l 1 ((π.ind f).evalInd g x v))
    (((π.ind f).smooth_ind g v).mono fun _ h x => congrArg (π.evalInd f 1) (h x))
  map_add' v w := π.ext_ind _ fun _ => by simp only [evalInd_mkInd, map_add]
  map_smul' c v := π.ext_ind _ fun _ => by simp only [evalInd_mkInd, map_smul, RingHom.id_apply]
  comm' _ _ := π.ext_ind _ fun _ => rfl

lemma indFlatten_eval (v : (π.ind f).ind g) (x : G) :
    π.evalInd (g.comp f) x (π.indFlatten f g v) =
      π.evalInd f 1 ((π.ind f).evalInd g x v) := rfl

lemma indFlatten_eval_mul (v : (π.ind f).ind g) (h : H) (x : G) :
    π.evalInd (g.comp f) (g h * x) (π.indFlatten f g v) =
      π.evalInd f h ((π.ind f).evalInd g x v) := by
  rw [indFlatten_eval, evalInd_mul, evalInd_ρ, one_mul]

def indTrans : ((π.ind f).ind g).Iso (π.ind (g.comp f)) :=
  (π.indFlatten f g).ofBijective (by
    constructor
    · intro v w e
      refine (π.ind f).ext_ind g fun x => π.ext_ind f fun h => ?_
      rw [← indFlatten_eval_mul, ← indFlatten_eval_mul, e]
    · let T : (((π.ind (g.comp f)).pull g).pull f).Hom π := π.indEval (g.comp f)
      intro v
      refine ⟨T.toInd.toInd v, π.ext_ind _ fun x => ?_⟩
      rw [indFlatten_eval, evalInd_toInd, evalInd_toInd, ρ_one]
      change π.evalInd _ 1 _ = _
      rw [evalInd_ρ, one_mul])

lemma evalInd_trans (v : (π.ind f).ind g) (x : G) :
    π.evalInd (g.comp f) x (π.indTrans f g v) =
      π.evalInd f 1 ((π.ind f).evalInd g x v) := rfl

lemma evalInd_trans_symm (v : π.ind (g.comp f)) (h : H) (x : G) :
    π.evalInd f h ((π.ind f).evalInd g x ((π.indTrans f g).symm v)) =
      π.evalInd (g.comp f) (g h * x) v := by
  rw [← indFlatten_eval_mul]
  exact congrArg _ ((π.indTrans f g).apply_symm_apply v)

lemma compact_cind_finite {S : Set (π.cind f)} (hS : S.Finite) :
    ∃ C : Set H, IsCompact C ∧ ∀ v ∈ S, ∀ h,
      π.evalCind f h v ≠ 0 → ∃ l, ∃ x ∈ C, h = f l * x := by
  choose C hC hv using π.compact_cind f
  refine ⟨_, hS.isCompact_biUnion (fun v _ => hC v), ?_⟩
  intro v hvS h hh
  obtain ⟨l,x,hx,e⟩ := hv v h hh
  exact ⟨l,x,mem_iUnion₂_of_mem hvS hx,e⟩

lemma cindFlatten_compact (v : (π.cind f).cind g) :
    BoundedMod (g.comp f) {x | π.evalCind f 1 ((π.cind f).evalCind g x v) ≠ 0} := by
  obtain ⟨C,hC,hv⟩ := (π.cind f).compact_cind g v
  have := isCompact_iff_compactSpace.mp hC
  obtain ⟨D,hD,h⟩ := π.compact_cind_finite f
    (((π.cind f).locallyConstant_cind g v).comp_continuous
      (continuous_subtype_val (p := (· ∈ C)))).range_finite
  refine ⟨_, (hD.image g.continuous).mul hC, ?_⟩
  intro x hx
  change π.evalCind _ _ _ ≠ 0 at hx
  obtain ⟨h₀,y,hy,rfl⟩ := hv x (fun e => hx (by rw [e, map_zero]))
  rw [evalCind_mul, evalCind_ρ, one_mul] at hx
  obtain ⟨l,z,hz,rfl⟩ := h _ ⟨⟨y,hy⟩, rfl⟩ h₀ hx
  exact ⟨l,g z * y, ⟨_,⟨z,hz,rfl⟩,y,hy,rfl⟩, by rw [map_mul, mul_assoc]; rfl⟩

def cindFlatten : ((π.cind f).cind g).Hom (π.cind (g.comp f)) :=
  ((π.indFlatten f g).comp
    (((π.cindToInd f).ind g).comp ((π.cind f).cindToInd g))).toCind
    fun v => cindFlatten_compact π f g v

lemma cindFlatten_eval (v : (π.cind f).cind g) (x : G) :
    π.evalCind (g.comp f) x (π.cindFlatten f g v) =
      π.evalCind f 1 ((π.cind f).evalCind g x v) := rfl

lemma cindFlatten_eval_mul (v : (π.cind f).cind g) (h : H) (x : G) :
    π.evalCind (g.comp f) (g h * x) (π.cindFlatten f g v) =
      π.evalCind f h ((π.cind f).evalCind g x v) := by
  rw [cindFlatten_eval, evalCind_mul, evalCind_ρ, one_mul]

lemma cindFlatten_injective : Function.Injective (π.cindFlatten f g) := by
  intro v w e
  refine (π.cind f).ext_cind g fun x => π.ext_cind f fun h => ?_
  rw [← cindFlatten_eval_mul, ← cindFlatten_eval_mul, e]

variable {g}

lemma cindFlatten_surjective (hg : IsClosedEmbedding g) :
    Function.Surjective (π.cindFlatten f g) := by
  let T : (((π.cind (g.comp f)).pull g).pull f).Hom π := π.cindEval (g.comp f)
  have e (h : H) (v : π.cind (g.comp f)) :
      π.evalInd f h (T.toInd v) = π.evalCind (g.comp f) (g h) v := by
    rw [evalInd_toInd, pull_ρ]
    change π.evalCind _ 1 _ = _
    rw [evalCind_ρ, one_mul]
  have hs (v : π.cind (g.comp f)) : T.toInd v ∈ π.compactSub f := by
    obtain ⟨C,hC,hv⟩ := π.compact_cind _ v
    refine ⟨_, hg.isCompact_preimage hC, ?_⟩
    intro h hh
    rw [e] at hh
    obtain ⟨l,x,hx,he⟩ := hv _ hh
    refine ⟨l, (f l)⁻¹ * h, ?_, by simp⟩
    change g ((f l)⁻¹ * h) ∈ C
    rw [map_mul, map_inv, he]
    change (g (f l))⁻¹ * (g (f l) * x) ∈ C
    simpa
  intro v
  let w := (T.toInd.toCind hs).toInd v
  have ew (h : H) (x : G) :
      π.evalCind f h ((π.cind f).evalInd g x w) =
        π.evalCind (g.comp f) (g h * x) v := e h ((π.cind _).ρ x v)
  have hw : w ∈ (π.cind f).compactSub g := by
    obtain ⟨C,hC,hv⟩ := π.compact_cind _ v
    refine ⟨C,hC,?_⟩
    intro x hx
    by_contra hn
    refine hx (π.ext_cind f fun h => ?_)
    rw [ew, map_zero]
    by_contra hh
    obtain ⟨l,y,hy,he⟩ := hv _ hh
    exact hn ⟨h⁻¹ * f l,y,hy,by
      rw [map_mul, map_inv, mul_assoc]
      exact (eq_inv_mul_iff_mul_eq).mpr he⟩
  refine ⟨⟨w,hw⟩, π.ext_cind _ fun x => ?_⟩
  erw [cindFlatten_eval]
  exact (ew 1 x).trans (by rw [map_one, one_mul])

def cindTrans (hg : IsClosedEmbedding g) :
    ((π.cind f).cind g).Iso (π.cind (g.comp f)) :=
  (π.cindFlatten f g).ofBijective
    ⟨π.cindFlatten_injective f g, π.cindFlatten_surjective f hg⟩

lemma evalCind_trans (hg : IsClosedEmbedding g) (v : (π.cind f).cind g) (x : G) :
    π.evalCind (g.comp f) x (π.cindTrans f hg v) =
      π.evalCind f 1 ((π.cind f).evalCind g x v) := rfl

lemma evalCind_trans_symm (hg : IsClosedEmbedding g)
    (v : π.cind (g.comp f)) (h : H) (x : G) :
    π.evalCind f h ((π.cind f).evalCind g x ((π.cindTrans f hg).symm v)) =
      π.evalCind (g.comp f) (g h * x) v := by
  rw [← cindFlatten_eval_mul]
  exact congrArg _ ((π.cindTrans f hg).apply_symm_apply v)

end

variable [IsTopologicalGroup G] (π : SmRep G) {f : H →ₜ* G}

def pullInd (hf : Function.Surjective f) : ((π.pull f).ind f).Iso π := by
  let e : ((π.pull f).ind f).Hom π := ⟨(π.pull f).evalInd f 1, fun g v => by
    obtain ⟨h,rfl⟩ := hf g
    exact ((π.pull f).indEval f).comm h v⟩
  refine e.ofInverse (Hom.id (π.pull f)).toInd ?_ ?_
  · exact fun v => (π.pull f).ext_ind f fun g => by
      rw [evalInd_toInd, Hom.id_apply, ← e.comm]
      change (π.pull f).evalInd _ 1 _ = _
      rw [evalInd_ρ, one_mul]
  · exact π.ρ_one

lemma pullInd_apply (hf : Function.Surjective f) (v : (π.pull f).ind f) :
    π.pullInd hf v = (π.pull f).evalInd f 1 v := rfl

lemma evalInd_pullInd_symm (hf : Function.Surjective f) (v : π) (g : G) :
    (π.pull f).evalInd f g ((π.pullInd hf).symm v) = π.ρ g v := rfl

def pullCind (hf : Function.Surjective f) : ((π.pull f).cind f).Iso π :=
  ((π.pull f).cindIsoInd (.of_surjective hf)).trans (π.pullInd hf)

lemma pullCind_apply (hf : Function.Surjective f) (v : (π.pull f).cind f) :
    π.pullCind hf v = (π.pull f).evalCind f 1 v := rfl

lemma evalCind_pullCind_symm (hf : Function.Surjective f) (v : π) (g : G) :
    (π.pull f).evalCind f g ((π.pullCind hf).symm v) = π.ρ g v :=
  (evalCind_symm_cindIsoInd (.of_surjective hf) ((π.pullInd hf).symm v) g).trans
    (π.evalInd_pullInd_symm hf v g)

def indId : (π.ind (.id G)).Iso π :=
  π.pullInd (f := .id G) (fun g => ⟨g,rfl⟩)

def cindId : (π.cind (.id G)).Iso π :=
  π.pullCind (f := .id G) (fun g => ⟨g,rfl⟩)

end OAI.NumberTheory.Langlands.SmRep
