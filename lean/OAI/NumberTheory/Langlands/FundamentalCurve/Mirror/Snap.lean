module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Sampler

/-! Patching local samples into tapes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle
open scoped Ac


variable {C : Ac.{0}} [Abel C]

/-- Candidate finite approximations to a tape. The sample on e may be
larger than the true sample when e is too small. -/
structure Snap (σ : Type) (X : C) where
  cut : ∀ {I : Type} [Fintype I], (I → σ) → Sb ((Col.num I).eval X)

namespace Snap

variable {σ : Type} {X : C} {I J : Type} [Fintype I] [Fintype J] (S : Snap σ X)

def vote (e : I → σ) (y : I → El X) : Prop :=
  ∃ z ∈ S.cut e, ∀ i, (Col.copies I X).proj i z = y i

abbrev obj (e : I → σ) := (S.cut e).obj

def val (e : I → σ) (i : I) : Mor (S.obj e) X := (S.cut e).incl ≫ₐ (Col.copies I X).proj i

def read (e : I → σ) (w : El (S.obj e)) (i) := S.val e i w

lemma vote_iff (e : I → σ) (y) : S.vote e y ↔ ∃ w, S.read e w = y := by
  simp only [vote,Sb.mem_iff]
  constructor
  · rintro ⟨_,⟨w,rfl⟩,he⟩; exact ⟨w,funext (by simpa [read,val])⟩
  · rintro ⟨w,rfl⟩; exact ⟨_,⟨w,rfl⟩,by simp [read,val]⟩

lemma voted (e : I → σ) (w) : S.vote e (S.read e w) := (S.vote_iff ..).mpr ⟨w,rfl⟩

lemma read_injective (e : I → σ) : Function.Injective (S.read e) := fun _ _ he =>
  (S.cut e).incl_monic (Tape.pack_ext (Col.copies I X) (by
    simpa [read,val] using congrFun he))

def Valid := ∀ {I J : Type} [Fintype I] [Fintype J] {e : I → σ} {y},
  S.vote e y → ∀ r : J → I, S.vote (e ∘ r) (y ∘ r)

def Reads (b : I → σ) (e : J → σ) :=
  ∀ r, b = e ∘ r → ∀ y, S.vote e y → y ∘ r = 0 → y = 0

def good (f : σ → El X) :=
  ∀ {I : Type} [Fintype I] (e : I → σ), S.vote e (f ∘ e)

lemma lift {e : I → σ} {B : C} (v : I → Mor B X) (h : ∀ w, S.vote e (fun i => v i w)) :
    ∃ u : Mor B (S.obj e), ∀ w i, S.read e (u w) i = v i w := by
  have mem : ((Col.copies I X).lift v).range ≤ S.cut e := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨z,hz,he⟩ := h w
    convert hz using 1
    exact Tape.pack_ext _ (fun i => by rw [he,← Mor.seq_apply, Pack.lift_proj])
  obtain ⟨u,hu⟩ := (S.cut e).incl_monic.exists_lift ((Col.copies I X).lift v) (by rw [Sb.range_incl]; exact mem)
  exact ⟨u,fun w i => by rw [read,val,← Mor.seq_apply,← Mor.seq_assoc,hu,Pack.lift_proj]⟩

variable [Measured C]

/-- A chart holds the maximum rank and reads every panel extending it. -/
structure Chart (b : I → σ) : Prop where
  read {J : Type} [Fintype J] (e : J → σ) : S.Reads b e
  full {J : Type} [Fintype J] (e : J → σ) :
    Set.range b ⊆ Set.range e → rk (S.cut b) ≤ rk (S.cut e)

variable {S} {b : I → σ}

omit [Measured C] in
private lemma Reads.proj (h : S.Valid) {e : J → σ} (hr : S.Reads b e)
    {r} (hb : b = e ∘ r) :
    ∃ p : Mor (S.obj e) (S.obj b), p.Monic ∧ ∀ x i, S.read b (p x) i = S.read e x (r i) := by
  obtain ⟨p,hp⟩ := S.lift (e:=b) (fun i => S.val e (r i)) (fun w => hb ▸ h (S.voted e w) r)
  have monic : p.Monic := by
    intro x y hxy
    have hz : S.read e (x-y) ∘ r = 0 := funext fun i => by
      rw [Function.comp_apply,read,← hp,Mor.map_sub,hxy,sub_self]; simp [read]
    exact sub_eq_zero.mp (S.read_injective e (by
      rw [hr _ hb _ (S.voted ..) hz]; ext; simp [read]))
  exact ⟨p,monic,hp⟩

lemma Reads.rk_le (h : S.Valid) {e : J → σ} (hr : S.Reads b e)
    (he : Set.range b ⊆ Set.range e) : rk (S.cut e) ≤ rk (S.cut b) := by
  choose r hb using fun i => he ⟨i,rfl⟩
  obtain ⟨_,hm,_⟩ := hr.proj h (r:=r) (funext hb).symm
  exact (len C).monic_le hm

lemma Reads.pull (h : S.Valid) {e : J → σ} (hr : S.Reads b e)
    (hk : rk (S.cut b) ≤ rk (S.cut e)) {r} (hb : b = e ∘ r) :
    ∃ u : Mor (S.obj b) (S.obj e), ∀ x, S.read e (u x) ∘ r = S.read b x := by
  obtain ⟨p,monic,hp⟩ := hr.proj h hb
  have epi : p.Epic := (len_faithful C).epic_of_rk
    ((len C).rk_monic monic |>.trans ((len C).monic_le monic |>.antisymm hk))
  obtain ⟨u,hu⟩ := monic.exists_lift (aid _) (by rw [epi.range]; exact le_top)
  exact ⟨u,fun x => funext fun i => by rw [Function.comp_apply,← hp,
    ← Mor.seq_apply,hu,Mor.aid_apply]⟩

omit [Measured C] [Fintype I] in
lemma Reads.unique {e : J → σ} (hr : S.Reads b e) {r} (hb : b = e ∘ r)
    {y y'} (hy : S.vote e y) (hy' : S.vote e y') (he : y ∘ r = y' ∘ r) : y = y' := by
  obtain ⟨w,rfl⟩ := (S.vote_iff ..).mp hy
  obtain ⟨w',rfl⟩ := (S.vote_iff ..).mp hy'
  have sub : S.read e (w-w') = S.read e w - S.read e w' :=
    funext fun _ => Mor.map_sub ..
  refine sub_eq_zero.mp (sub ▸ hr _ hb _ (S.voted ..) ?_)
  rw [sub]; exact funext fun i => sub_eq_zero.mpr (congrFun he i)

namespace Chart

variable (h : S.Valid) (c : S.Chart b)

include h c

lemma add (e : J → σ) :
    ∃ u : Mor (S.obj b) (S.obj (Sum.elim b e)),
      ∀ x, S.read _ (u x) ∘ Sum.inl = S.read b x :=
  (c.read _).pull h (c.full _ (by rintro _ ⟨i,rfl⟩; exact ⟨Sum.inl i,rfl⟩)) (by ext; rfl)

lemma see (s : σ) :
    ∃ f : Mor (S.obj b) X,
      ∀ {J : Type} [Fintype J] (e : J → σ) (r) (j : J), b = e ∘ r → s = e j →
        ∀ y, S.vote e y → ∀ x, y ∘ r = S.read b x → y j = f x := by
  obtain ⟨u,hu⟩ := c.add h (fun _ : Unit => s)
  refine ⟨u ≫ₐ S.val _ (.inr ()),?_⟩
  intro J _ e r j hb hs y hy x hx
  have he : Sum.elim b (fun _ : Unit => s) = e ∘ Sum.elim r (fun _ => j) :=
    funext (by rintro (i|_); exact congrFun hb i; exact hs)
  have eq := (c.read _).unique (r := Sum.inl) (by ext; rfl)
    (S.voted _ (u x)) (y' := y ∘ Sum.elim r (fun _ => j))
    (he.symm ▸ h hy _) ((hu x).trans hx.symm)
  rw [Mor.seq_apply]
  exact congrFun eq.symm (.inr ())

lemma patch :
    ∃ T : Tape σ X, T.mass = rk (S.cut b) ∧ ∀ f, f ∈ T ↔ S.good f := by
  classical
  choose v hv using c.see h
  have here x i : S.read b x i = v (b i) x :=
    hv _ b id i rfl rfl _ (S.voted ..) x rfl
  have detect : ∃ d : Finset σ, ∀ x y, (∀ s ∈ d, v s x = v s y) → x = y :=
    ⟨Finset.univ.image b, fun x y hx => S.read_injective b
      (funext fun i => by rw [here,here]; exact hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  refine ⟨⟨_,v,detect⟩,rfl,fun f => ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩ J _ e
    obtain ⟨u,hu⟩ := c.add h e
    convert h (S.voted _ (u x)) Sum.inr using 1
    · rfl
    exact funext fun j => (hv _ (Sum.elim b e) Sum.inl (.inr j) (by ext; rfl) rfl _
      (S.voted ..) x (hu x)).symm
  · intro hf
    obtain ⟨x,hx⟩ := (S.vote_iff ..).mp (hf b)
    exact ⟨x,funext fun s => (hv s (Sum.elim b (fun _ : Unit => s)) Sum.inl (.inr ())
      (by ext; rfl) rfl _ (hf _) x hx.symm).symm⟩

end Chart

end Snap


namespace Snap
variable {σ : Type} {X : C} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {S : Snap σ X} [Measured C]

omit [Fintype I] in
lemma Reads.shrink (h : S.Valid) {b : I → σ} {e : J → σ} {f : K → σ}
    (hr : S.Reads b f) (k : J → K) (he : e = f ∘ k)
    (hk : rk (S.cut e) ≤ rk (S.cut f)) : S.Reads b e := by
  intro r hb y hy hz
  have he' : S.Reads e f := fun _ d _ y z =>
    hr _ (hb.trans (d ▸ Function.comp_assoc ..)) _ y (funext (fun i => congrFun z (r i)))
  obtain ⟨u,hu⟩ := he'.pull h hk he
  obtain ⟨x,rfl⟩ := (S.vote_iff ..).mp hy
  have hx : S.read f (u x) = 0 :=
    hr (k ∘ r) (hb.trans (by rw [he,Function.comp_assoc])) _ (S.voted ..) (by
      rw [← Function.comp_assoc,hu,hz])
  rw [← hu,hx]; rfl

omit [Measured C] in
lemma patch_sample {T : Tape σ X} (h : ∀ f ∈ T, S.good f) (e : I → σ) :
    T.sample (Col.copies I X) e ≤ S.cut e := by
  intro x hx
  obtain ⟨f,hf,he⟩ := (T.mem_sample ..).mp hx
  obtain ⟨z,hz,eq⟩ := h f hf e
  exact (Tape.pack_ext _ (fun i => (eq i).trans (he i))) ▸ hz
end Snap

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
