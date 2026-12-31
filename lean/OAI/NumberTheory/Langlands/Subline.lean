module

public import OAI.NumberTheory.Langlands.ShortSeq
public import OAI.NumberTheory.Langlands.Change

/-! # Direct summand lines -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

@[ext]
structure Subline (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] where
  sub : Submodule R M
  rank : HasRank R sub 1
  split : LeftSplit sub.subtype

variable {R M N P : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

lemma LeftSplit.of_post {f : M →ₗ[R] N} {g : M →ₗ[R] P}
    (hg : LeftSplit g) (t : N →ₗ[R] P) (h : ∀ x, t (f x) = g x) : LeftSplit f := by
  obtain ⟨p,hp⟩ := hg
  exact ⟨p.comp t,fun x => by rw [LinearMap.comp_apply,h,hp]⟩

lemma LeftSplit.range {f : M →ₗ[R] N} (hf : LeftSplit f) :
    LeftSplit (LinearMap.range f).subtype := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨f.rangeRestrict.comp p, ?_⟩
  rintro ⟨_,x,rfl⟩
  exact Subtype.ext (congrArg f (hp x))

namespace Subline

def range {f : M →ₗ[R] N} (hm : HasRank R M 1) (hf : LeftSplit f) :
    Subline R N :=
  ⟨LinearMap.range f,hm.equiv (LinearEquiv.ofInjective f hf.injective),hf.range⟩

variable {S N' : Type} [CommRing S] [AddCommGroup N'] [Module S N'] {σ : R →+* S}
    (l : Subline R M) {f : M →ₛₗ[σ] N'}

lemma unique {l' : Subline R M} (h : l.sub ≤ l'.sub) : l = l' := by
  have k : LeftSplit (Submodule.inclusion h) := l.split.of_post l'.sub.subtype fun _ => rfl
  apply Subline.ext
  exact le_antisymm h (fun x hx => by
    obtain ⟨y,hy⟩ := (k.bijective l.rank l'.rank).2 ⟨x,hx⟩
    change (⟨x,hx⟩ : l'.sub).val ∈ _
    rw [← hy]
    exact y.2)

lemma isBC (hf : IsBC f) (l' : Subline S N') (h : ∀ x ∈ l.sub, f x ∈ l'.sub) :
    IsBC (f.restrict h) :=
  l.split.isBC l.rank l'.rank hf l'.sub.subtype fun _ => rfl

lemma eq_map (hf : IsBC f) {l' l'' : Subline S N'}
    (h : ∀ x ∈ l.sub, f x ∈ l'.sub) (g : ∀ x ∈ l.sub, f x ∈ l''.sub) :
    l' = l'' := by
  apply l'.unique
  intro x hx
  change (⟨x,hx⟩ : l'.sub).val ∈ _
  generalize (⟨x,hx⟩ : l'.sub) = y
  induction y using (l.isBC hf l' h).inductionOn with
  | mem x => exact g _ x.2
  | add _ _ hx hy => exact add_mem hx hy
  | smul a _ hx => exact l''.sub.smul_mem a hx

lemma exists_map (hf : IsBC f) : ∃ l' : Subline S N', ∀ x ∈ l.sub, f x ∈ l'.sub := by
  have hi := isBC_toChange σ l.sub
  have h : LeftSplit (hi.lift (f.comp l.sub.subtype)) := by
    obtain ⟨p,hp⟩ := l.split
    let i := hi.lift (f.comp l.sub.subtype)
    let q := hf.lift ((toChange σ _).comp p)
    suffices q.comp i = LinearMap.id from ⟨q,DFunLike.congr_fun this⟩
    unfold q i
    apply hi.ext
    intro x
    rw [LinearMap.comp_apply,IsBC.lift_apply,LinearMap.comp_apply,IsBC.lift_apply,
      LinearMap.comp_apply,hp]
    rfl
  exact ⟨range (l.rank.baseChange hi) h,fun x hx => ⟨_,hi.lift_apply _ ⟨x,hx⟩⟩⟩

def map (hf : IsBC f) : Subline S N' := (l.exists_map hf).choose

lemma map_mem (hf : IsBC f) : ∀ x ∈ l.sub, f x ∈ (l.map hf).sub :=
  (l.exists_map hf).choose_spec

lemma map_unique (hf : IsBC f) (l' : Subline S N')
    (h : ∀ x ∈ l.sub, f x ∈ l'.sub) : l.map hf = l' :=
  l.eq_map hf (l.map_mem hf) h

end OAI.NumberTheory.Langlands.Subline
