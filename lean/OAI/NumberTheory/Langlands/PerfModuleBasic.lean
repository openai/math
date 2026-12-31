module

public import OAI.NumberTheory.Langlands.PerfModuleDefs
public import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic
public import OAI.NumberTheory.Langlands.ShortSeq

/-!
# Finite-projective resolutions and syzygies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open LinearMap Function

variable {R M N K F U : Type} [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup K] [AddCommGroup F] [AddCommGroup U]
  [Module R M] [Module R N] [Module R K] [Module R F] [Module R U] {n : ℕ}

namespace PerfLength

/-- Compare two presentations by forming the fiber product of their sources. -/
lemma pb {i : K →ₗ[R] F} {p : F →ₗ[R] M} {j : U →ₗ[R] N} {q : N →ₗ[R] M}
    (s : ShortSeq i p) (t : ShortSeq j q) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Module R H)
      (a : K →ₗ[R] H) (b : H →ₗ[R] N) (c : U →ₗ[R] H) (d : H →ₗ[R] F),
      ShortSeq a b ∧ ShortSeq c d := by
  let V := ker ((p.comp (fst R F N)) - q.comp (snd ..))
  have mem {x : F × N} : x ∈ V ↔ p x.1 = q x.2 := sub_eq_zero
  refine ⟨V, _, _, (i.prod 0).codRestrict V (fun x => mem.mpr (by
      change p (i x) = q 0
      rw [map_zero]
      exact (s.exact _).mpr ⟨x,rfl⟩)),
    (snd ..).comp V.subtype, ((0 : U →ₗ[R] F).prod j).codRestrict V (fun y => mem.mpr (by
      change p 0 = q (j y)
      rw [map_zero]
      exact ((t.exact _).mpr ⟨y,rfl⟩).symm)),
    (fst ..).comp V.subtype, ⟨fun _ _ e => s.inj (congrArg (fun x : V => x.val.1) e), ?_, ?_⟩,
    ⟨fun _ _ e => t.inj (congrArg (fun x : V => x.val.2) e), ?_, ?_⟩⟩
  · intro x
    constructor
    · intro e
      change x.val.2 = 0 at e
      obtain ⟨y,h⟩ := (s.exact x.val.1).mp (by rw [mem.mp x.prop,e,map_zero])
      exact ⟨y,Subtype.ext (Prod.ext h e.symm)⟩
    · rintro ⟨_,rfl⟩
      rfl
  · intro x
    obtain ⟨y,h⟩ := s.surj (q x)
    exact ⟨⟨(y,x),mem.mpr h⟩,rfl⟩
  · intro x
    constructor
    · intro e
      change x.val.1 = 0 at e
      obtain ⟨y,h⟩ := (t.exact x.val.2).mp (by rw [← mem.mp x.prop,e,map_zero])
      exact ⟨y,Subtype.ext (Prod.ext e.symm h)⟩
    · rintro ⟨_,rfl⟩
      rfl
  · intro x
    obtain ⟨y,h⟩ := t.surj (p x)
    exact ⟨⟨(x,y),mem.mpr h.symm⟩,rfl⟩

lemma zero_iff : PerfLength R 0 M ↔ FiniteProjective R M := by rw [PerfLength]

lemma intro {i : K →ₗ[R] F} {p : F →ₗ[R] M} (s : ShortSeq i p)
    (hf : FiniteProjective R F) (hk : PerfLength R n K) : PerfLength R (n+1) M := by
  rw [PerfLength]
  exact ⟨K,F,_,_,_,_,i,p,s.inj,s.exact,s.surj,hf,hk⟩

lemma congr (h : PerfLength R n M) (e : M ≃ₗ[R] N) : PerfLength R n N := by
  cases n with
  | zero =>
    rw [zero_iff] at *
    exact h.equiv e
  | succ n =>
    rw [PerfLength] at h
    obtain ⟨_,_,_,_,_,_,i,p,hi,s,hp,hf,hk⟩ := h
    apply intro (p := e.toLinearMap.comp p) ⟨hi, fun x => ?_, e.surjective.comp hp⟩ hf hk
    simpa using s x

lemma step (h : PerfLength R n M) : PerfLength R (n+1) M := by
  induction n generalizing M with
  | zero =>
    apply intro (i := (ker (LinearMap.id : M →ₗ[R] M)).subtype)
      (p := LinearMap.id) ⟨Subtype.val_injective,exact_subtype_ker_map _,fun x => ⟨x,rfl⟩⟩
      (zero_iff.mp h)
    rw [ker_id,zero_iff]
    exact .of_instances ..
  | succ n ih =>
    rw [PerfLength] at h
    obtain ⟨_,_,_,_,_,_,_,_,hi,s,hp,hf,hk⟩ := h
    exact intro ⟨hi,s,hp⟩ hf (ih hk)

lemma mono (h : PerfLength R n M) {m : ℕ} (hle : n ≤ m) : PerfLength R m M := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.step

lemma finite (h : PerfLength R n M) : Module.Finite R M := by
  cases n with
  | zero => exact (zero_iff.mp h).finite
  | succ _ =>
    rw [PerfLength] at h
    obtain ⟨_,_,_,_,_,_,_,p,_,_,hp,hf,_⟩ := h
    have := hf.finite
    exact .of_surjective p hp

lemma finitePresentation (h : PerfLength R n M) : Module.FinitePresentation R M := by
  cases n with
  | zero =>
    cases zero_iff.mp h
    exact Module.finitePresentation_of_projective ..
  | succ _ =>
    rw [PerfLength] at h
    obtain ⟨_,F,_,_,_,_,_,p,_,s,hp,hf,hk⟩ := h
    cases hf
    have := Module.finitePresentation_of_projective R F
    apply Module.finitePresentation_of_surjective p hp
    rw [s.linearMap_ker_eq]
    have := hk.finite
    rw [← Submodule.map_top]
    exact Module.Finite.fg_top.map _

/-- Adding a finite projective summand does not change length. -/
lemma prod_iff (hp : FiniteProjective R N) :
    PerfLength R n (M × N) ↔ PerfLength R n M := by
  cases n with
  | zero =>
    rw [zero_iff,zero_iff]
    exact ⟨fun h => h.retract (inl ..) (fst ..) rfl, fun h => h.prod hp⟩
  | succ n =>
    constructor
    · intro h
      rw [PerfLength] at h
      obtain ⟨K,F,_,_,_,_,i,p,hi,s,hp',hf,hk⟩ := h
      let l := (snd ..).comp p
      let j := i.codRestrict (ker l) fun x => by
        change (p (i x)).2 = 0
        rw [(s _).mpr ⟨x,rfl⟩]
        rfl
      let q := (fst ..).comp (p.comp (ker l).subtype)
      have t : ShortSeq (ker l).subtype l := ⟨Subtype.val_injective,
        exact_subtype_ker_map _, (show Surjective Prod.snd from fun y => ⟨(0,y),rfl⟩).comp hp'⟩
      have := hp.projective
      obtain ⟨r,hr⟩ := t.leftSplit
      refine intro (i := j) (p := q) ⟨fun _ _ e => hi (congrArg Subtype.val e), ?_, ?_⟩
        (hf.retract (ker l).subtype r (ext hr)) hk
      · intro x
        constructor
        · intro e
          obtain ⟨y,g⟩ := (s x.val).mp (Prod.ext e x.prop)
          exact ⟨y,Subtype.ext g⟩
        · rintro ⟨y,rfl⟩
          exact congrArg Prod.fst ((s _).mpr ⟨y,rfl⟩)
      · intro x
        obtain ⟨y,g⟩ := hp' (x,0)
        exact ⟨⟨y,congrArg Prod.snd g⟩,congrArg Prod.fst g⟩
    · intro h
      rw [PerfLength] at h
      obtain ⟨_,_,_,_,_,_,i,p,hi,s,hp',hf,hk⟩ := h
      refine intro (i := i.prod 0) (p := p.prodMap LinearMap.id)
        ⟨fun _ _ e => hi (congrArg Prod.fst e), ?_, ?_⟩ (hf.prod hp) hk
      · intro x
        constructor
        · intro e
          obtain ⟨y,g⟩ := (s x.1).mp (congrArg Prod.fst e)
          exact ⟨y,Prod.ext g (congrArg Prod.snd e).symm⟩
        · rintro ⟨y,rfl⟩
          exact Prod.ext ((s _).mpr ⟨y,rfl⟩) rfl
      · intro x
        obtain ⟨y,g⟩ := hp' x.1
        exact ⟨(y,x.2), Prod.ext g rfl⟩

lemma iff_of_exact {i : M →ₗ[R] N} {p : N →ₗ[R] F} (s : ShortSeq i p)
    (h : FiniteProjective R F) : PerfLength R n N ↔ PerfLength R n M := by
  have := h.projective
  obtain ⟨e,_⟩ := ((s.exact.split_tfae s.inj s.surj).out 1 3).mp
    (Module.projective_lifting_property _ LinearMap.id s.surj)
  rw [← prod_iff h (M := M)]
  exact ⟨fun hn => hn.congr e, fun hm => hm.congr e.symm⟩

lemma syzygy {i : K →ₗ[R] F} {p : F →ₗ[R] M} (s : ShortSeq i p)
    (h : FiniteProjective R F) (hm : PerfLength R (n+1) M) : PerfLength R n K := by
  rw [PerfLength] at hm
  obtain ⟨_,_,_,_,_,_,_,_,hj,t,hq,hg,hl⟩ := hm
  obtain ⟨_,_,_,_,_,_,_,s,t⟩ := pb s ⟨hj,t,hq⟩
  exact (iff_of_exact s hg).mp ((iff_of_exact t h).mpr hl)

lemma perfModule (h : PerfLength R n M) : PerfModule R M := ⟨_,h⟩

end PerfLength

namespace PerfModule

lemma finite (h : PerfModule R M) : Module.Finite R M := h.elim fun _ => PerfLength.finite

lemma finitePresentation (h : PerfModule R M) : Module.FinitePresentation R M :=
  h.elim fun _ => PerfLength.finitePresentation

lemma fp (h : FiniteProjective R M) : PerfModule R M := ⟨_,PerfLength.zero_iff.mpr h⟩

end PerfModule

end OAI.NumberTheory.Langlands
