module

public import OAI.NumberTheory.Langlands.SmRep.LengthDefs
public import OAI.NumberTheory.Langlands.SmRep.Exact

/-!
# Subquotients
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}

namespace IsSubquotient

lemma of_injective {f : π.Hom σ} (hf : Function.Injective f) : π.IsSubquotient σ :=
  ⟨π,f,.id π,hf,fun x => ⟨x,rfl⟩⟩

lemma of_surjective {f : σ.Hom π} (hf : Function.Surjective f) : π.IsSubquotient σ :=
  ⟨σ,.id σ,f,fun _ _ h => h,hf⟩

@[refl] lemma refl (π : SmRep G) : π.IsSubquotient π :=
  of_injective (f := .id π) (fun _ _ h => h)

/-- An injection to a quotient exhibits a subquotient. -/
lemma of_quotient {i : π.Hom σ} {p : τ.Hom σ} (hi : Function.Injective i)
    (hp : Function.Surjective p) : π.IsSubquotient τ := by
  let S := i.range.comap p
  let f := i.lift hi (p.comp S.incl) (fun x => S.incl_mem x)
  have hf x : i (f x) = p (S.incl x) := i.lift_apply ..
  refine ⟨τ.sub S, S.incl, f, S.ses.injective, ?_⟩
  intro x
  obtain ⟨y,hy⟩ := hp (i x)
  exact ⟨⟨y,x,hy.symm⟩, hi ((hf _).trans hy)⟩

lemma trans (h : π.IsSubquotient σ) (h' : σ.IsSubquotient τ) : π.IsSubquotient τ := by
  obtain ⟨_,i,p,hi,hp⟩ := h
  obtain ⟨_,j,q,hj,hq⟩ := h'
  obtain ⟨W,f,g,hf,hg⟩ := of_quotient hi hq
  exact ⟨W, j.comp f, p.comp g, hj.comp hf, hp.comp hg⟩

lemma exists_sub (h : π.IsSubquotient σ) :
    ∃ (S : σ.Sub) (f : (σ.sub S).Hom π), Function.Surjective f := by
  obtain ⟨_,i,p,hi,hp⟩ := h
  exact ⟨i.range, p.comp (i.isoRange hi).symm.toHom, hp.comp (i.isoRange hi).symm.surjective⟩

lemma exists_quot (h : π.IsSubquotient σ) :
    ∃ (S : σ.Sub) (f : π.Hom (σ.quot S)), Function.Injective f := by
  obtain ⟨_,i,p,hi,hp⟩ := h
  let S := p.ker.map i
  let f := p.desc hp (S.proj.comp i)
    (fun x hx => (S.proj_eq_zero _).mpr ⟨x,hx,rfl⟩)
  have hf x : f (p x) = S.proj (i x) := p.desc_apply ..
  refine ⟨S,f,(injective_iff_map_eq_zero f).mpr ?_⟩
  intro x
  obtain ⟨x,rfl⟩ := hp x
  rw [hf, S.proj_eq_zero]
  rintro ⟨y,hy,hxy⟩
  rw [← hi hxy]
  exact hy

lemma subsingleton (h : π.IsSubquotient σ) (hs : Subsingleton σ) : Subsingleton π := by
  obtain ⟨_,_,_,hi,hp⟩ := h
  have := hi.subsingleton
  exact hp.subsingleton

end IsSubquotient

lemma IsIso.isSubquotient (h : π.IsIso σ) : π.IsSubquotient σ :=
  .of_injective (f := h.some.toHom) h.some.injective

lemma IsIso.isSubquotient_iff (h : π.IsIso σ) (h' : τ.IsIso ν) :
    π.IsSubquotient τ ↔ σ.IsSubquotient ν :=
  ⟨fun a => (h.symm.isSubquotient.trans a).trans h'.isSubquotient,
   fun a => (h.isSubquotient.trans a).trans h'.symm.isSubquotient⟩

lemma SES.isSubquotient_left {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p) :
    π.IsSubquotient σ :=
  .of_injective h.injective

lemma SES.isSubquotient_right {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p) :
    τ.IsSubquotient σ :=
  .of_surjective h.surjective

end OAI.NumberTheory.Langlands.SmRep
