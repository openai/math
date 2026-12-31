module

public import OAI.NumberTheory.Langlands.PerfModuleBasic

/-!
# Modules of perfect length at most one: extension and kernel
-/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands

open Function LinearMap

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {L M N P : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R L] [Module R M] [Module R N] [Module R P]
variable {i : L →ₗ[R] M} {q : M →ₗ[R] N}

lemma PerfLength.one_iff : PerfLength R 1 N ↔
    ∃ (L M : Type) (_ : AddCommGroup L) (_ : AddCommGroup M)
      (_ : Module R L) (_ : Module R M)
      (i : L →ₗ[R] M) (p : M →ₗ[R] N), ShortSeq i p ∧
        FiniteProjective R L ∧ FiniteProjective R M := by
  constructor
  · rw [PerfLength]
    rintro ⟨_,_,_,_,_,_,_,_,a,b,c,d,e⟩
    exact ⟨_,_,_,_,_,_,_,_,⟨a,b,c⟩,zero_iff.mp e,d⟩
  · rintro ⟨_,_,_,_,_,_,_,_,s,l,m⟩
    exact intro s m (zero_iff.mpr l)

namespace ShortSeq

lemma ker_equiv (s : ShortSeq i q) :
    Nonempty (L ≃ₗ[R] ker q) := by
  rw [s.exact.linearMap_ker_eq]
  exact ⟨LinearEquiv.ofInjective i s.inj⟩

lemma fp (s : ShortSeq i q) (hl : Module.FinitePresentation R L)
    (hn : Module.FinitePresentation R N) : Module.FinitePresentation R M := by
  have := (s.ker_equiv.some).finitePresentation_iff.mp hl
  exact Module.finitePresentation_of_ker q s.surj

lemma fp_left (s : ShortSeq i q) (hm : Module.FinitePresentation R M)
    (hn : PerfLength R 1 N) : Module.FinitePresentation R L := by
  obtain ⟨_,_,_,_,_,_,_,_,t,p,f⟩ := PerfLength.one_iff.mp hn
  obtain ⟨_,_,_,_,_,_,_,s,t⟩ := PerfLength.pb s t
  have := t.fp (PerfLength.zero_iff.mpr p).finitePresentation hm
  have := f.projective
  exact Module.finitePresentation_of_projective_of_exact _ _ s.inj s.surj s.exact

lemma splice {K F : Type} [AddCommGroup K] [AddCommGroup F] [Module R K] [Module R F]
    (s : ShortSeq i q) {a : K →ₗ[R] F} {p : F →ₗ[R] M} (t : ShortSeq a p)
    (b : L →ₗ[R] F) (h : ∀ x, p (b x) = i x) :
    ShortSeq (a.coprod b) (q.comp p) := by
  have eq (x : K × L) : p (a.coprod b x) = i x.2 := by
    rw [coprod_apply,map_add,h,(t.exact _).mpr ⟨_,rfl⟩,zero_add]
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_, s.surj.comp t.surj⟩
  · rintro ⟨x,y⟩ e
    obtain rfl : y = 0 := s.inj (by rw [← show p (a.coprod b (x,y)) = i y from eq _,e,
      map_zero,map_zero])
    obtain rfl : x = 0 := t.inj (by simpa using e)
    rfl
  · intro x
    constructor
    · intro e
      obtain ⟨y,hy⟩ := (s.exact (p x)).mp e
      obtain ⟨z,hz⟩ := (t.exact (x - b y)).mp (by rw [map_sub,h,hy,sub_self])
      exact ⟨(z,y),sub_eq_iff_eq_add.mp hz.symm |>.symm⟩
    · rintro ⟨⟨_,y⟩,rfl⟩
      rw [LinearMap.comp_apply,eq]
      exact (s.exact _).mpr ⟨y,rfl⟩

lemma perf_one_relate (s : ShortSeq i q) (hl : FiniteProjective R L) :
    PerfLength R 1 M ↔ PerfLength R 1 N := by
  rw [PerfLength.one_iff,PerfLength.one_iff]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,p,t,a,b⟩
    have := hl.projective
    obtain ⟨_,h⟩ := Module.projective_lifting_property p i t.surj
    exact ⟨_,_,_,_,_,_,_,_, s.splice t _ (DFunLike.ext_iff.mp h), a.prod hl,b⟩
  · rintro ⟨_,_,_,_,_,_,_,_,t,a,b⟩
    obtain ⟨_,_,_,_,_,_,_,s,t⟩ := PerfLength.pb s t
    exact ⟨_,_,_,_,_,_,_,_,t,a,PerfLength.zero_iff.mp
      ((PerfLength.iff_of_exact s b).mpr (PerfLength.zero_iff.mpr hl))⟩

lemma perf_one (s : ShortSeq i q) (hn : PerfLength R 1 N) :
    PerfLength R 1 M ↔ PerfLength R 1 L := by
  obtain ⟨_,_,_,_,_,_,_,_,t,a,b⟩ := PerfLength.one_iff.mp hn
  obtain ⟨_,_,_,_,_,_,_,s,t⟩ := PerfLength.pb s t
  exact (t.perf_one_relate a).symm.trans (PerfLength.iff_of_exact s b)

end ShortSeq
end OAI.NumberTheory.Langlands
