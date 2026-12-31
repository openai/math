module

public import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Constructing and factoring morphisms

* `Sb.IsGraph`, `IsSb.exists_mor`: a PP-definable function is realized by an arrow.
* `Mor.Monic.lift`, `Mor.Epic.desc`: use a containment of ranges resp. kernels.
* `Sb.lift` into subobject; `Sb.desc` out of quotient.
* `ExactA.lift` through injective first map; `ExactA.desc` through surjective second.
* `Mor.factor` epi to range.
* `Mor.Sends`, `Mor.Sends.restrict`, `Mor.Sends.onQuot`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bip

variable {C : Ac} [Abel C] {X Y Z W : C}

namespace Mor

theorem graph_injective : Function.Injective (@graph C _ X Y) := by
  intro f g h
  refine Mor.ext fun x => ?_
  have : pair x (g x) ∈ f.graph := by rw [h]; simp
  simpa using this

end Mor

namespace Sb

@[expose] def IsGraph (S : Sb (bip X Y)) : Prop := ∀ x, ∃! y, pair x y ∈ S

theorem isGraph_graph (f : Mor X Y) : IsGraph f.graph := by
  intro x
  exact ⟨f x, by simp, by simp⟩

theorem IsGraph.exists_graph {S : Sb (bip X Y)} (h : S.IsGraph) : ∃ f, Mor.graph f = S := by
  have hi : (S.incl ≫ₐ fst).IsIso := by
    rw [Mor.isIso_iff]
    constructor
    · intro p q e
      rw [Mor.seq_apply, Mor.seq_apply] at e
      apply S.incl_monic
      refine el_ext e ((h (fst.act (S.incl p))).unique ?_ ?_)
      · simp
      · rw [e]; simp
    · intro x
      obtain ⟨y, hxy⟩ := (h x).exists
      obtain ⟨z, hz⟩ := mem_iff.mp hxy
      exact ⟨z, by simp [hz]⟩
  refine ⟨hi.iso.inv ≫ₐ S.incl ≫ₐ snd, Sb.ext fun p => ?_⟩
  simp only [Mor.mem_graph, Mor.seq_apply]
  constructor
  · intro e
    refine mem_iff.mpr ⟨hi.iso.inv (fst.act p), el_ext ?_ e⟩
    rw [← Mor.seq_apply]
    exact hi.iso.inv_hom_apply _
  · intro hp
    obtain ⟨q, rfl⟩ := mem_iff.mp hp
    have : hi.iso.inv (fst.act (S.incl q)) = q := by
      rw [← Mor.seq_apply S.incl]
      exact hi.iso.hom_inv_apply q
    rw [this]

def IsGraph.mor {S : Sb (bip X Y)} (h : S.IsGraph) : Mor X Y := h.exists_graph.choose

@[simp] theorem IsGraph.graph_mor {S : Sb (bip X Y)} (h : S.IsGraph) : h.mor.graph = S :=
  h.exists_graph.choose_spec

end Sb

/-- Realizing a total single-valued PP relation. -/
theorem IsSb.exists_mor {R : El (bip X Y) → Prop} (h : IsSb R)
    (hg : ∀ x, ∃! y, R (pair x y)) :
    ∃ f : Mor X Y, ∀ x, R (pair x (f x)) := by
  let S : Sb (bip X Y) := ⟨_, h⟩
  obtain ⟨f, hf⟩ := Sb.IsGraph.exists_graph (S := S) hg
  refine ⟨f, fun x => ?_⟩
  change pair _ _ ∈ S
  rw [← hf]; simp

theorem IsSb.eq (f g : Mor X Y) : IsSb (fun x => f x = g x) :=
  (f - g).isSb_ker.congr (by simp [sub_eq_zero])

namespace Mor

theorem range_le_iff {f : Mor X Y} {S : Sb Y} :
    f.range ≤ S ↔ ∀ x, f x ∈ S := by
  constructor
  · exact fun h x => h ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩; exact h x

theorem le_ker_iff {S : Sb X} {f : Mor X Y} :
    S ≤ f.ker ↔ S.incl ≫ₐ f = 0 := by
  constructor
  · intro h
    refine Mor.ext fun x => ?_
    rw [seq_apply, zero_apply]
    exact h (S.incl_mem x)
  · intro h x hx
    obtain ⟨y, rfl⟩ := Sb.mem_iff.mp hx
    simpa using congr h y

theorem range_le_ker_iff {f : Mor X Y} {g : Mor Y Z} :
    f.range ≤ g.ker ↔ f ≫ₐ g = 0 := by
  rw [range_le_iff]
  constructor
  · exact fun h => Mor.ext fun x => by rw [seq_apply, zero_apply]; exact h x
  · exact fun h x => by simpa using congr h x

theorem Monic.exists_lift {i : Mor Y Z} (hi : i.Monic) (f : Mor X Z)
    (h : f.range ≤ i.range) : ∃ l : Mor X Y, l ≫ₐ i = f := by
  obtain ⟨l, hl⟩ := (IsSb.eq (snd ≫ₐ i : Mor (bip X Y) Z) (fst ≫ₐ f)).exists_mor (by
    intro x
    simp only [seq_apply, snd_pair, fst_pair]
    obtain ⟨y, hy⟩ := range_le_iff.mp h x
    exact ⟨y, hy, fun _ e => hi (e.trans hy.symm)⟩)
  exact ⟨l, Mor.ext fun x => by simpa using hl x⟩

def Monic.lift {i : Mor Y Z} (hi : i.Monic) (f : Mor X Z)
    (h : f.range ≤ i.range) : Mor X Y := (hi.exists_lift f h).choose

@[simp] theorem Monic.lift_seq {i : Mor Y Z} (hi : i.Monic) (f : Mor X Z)
    (h : f.range ≤ i.range) : hi.lift f h ≫ₐ i = f :=
  (hi.exists_lift f h).choose_spec

@[simp] theorem Monic.lift_seq_apply {i : Mor Y Z} (hi : i.Monic) (f : Mor X Z)
    (h : f.range ≤ i.range) (x) : i (hi.lift f h x) = f x := by
  rw [← seq_apply, Monic.lift_seq]

theorem ker_le_ker_iff {f : Mor X Y} {g : Mor X Z} :
    f.ker ≤ g.ker ↔ ∀ x y, f x = f y → g x = g y := by
  constructor
  · intro h x y e
    have : x-y ∈ g.ker := h (by simp [e])
    simpa [sub_eq_zero] using this
  · intro h x e
    simpa using h x 0 (by simpa using e)

theorem Epic.exists_desc {p : Mor X Y} (hp : p.Epic) (f : Mor X Z)
    (h : p.ker ≤ f.ker) : ∃ d : Mor Y Z, p ≫ₐ d = f := by
  obtain ⟨d, hd⟩ := (bip.lift p f).range.isSb.exists_mor (by
    intro y
    obtain ⟨x, rfl⟩ := hp y
    refine ⟨f x, ⟨x, by simp⟩, ?_⟩
    rintro z ⟨u, hu⟩
    rw [bip.lift_apply, pair_inj] at hu
    exact hu.2.symm.trans (ker_le_ker_iff.mp h _ _ hu.1))
  refine ⟨d, Mor.ext fun x => ?_⟩
  obtain ⟨u, hu⟩ := hd (p x)
  rw [bip.lift_apply, pair_inj] at hu
  rw [seq_apply, ← hu.2]
  exact ker_le_ker_iff.mp h _ _ hu.1

def Epic.desc {p : Mor X Y} (hp : p.Epic) (f : Mor X Z)
    (h : p.ker ≤ f.ker) : Mor Y Z := (hp.exists_desc f h).choose

@[simp] theorem Epic.seq_desc {p : Mor X Y} (hp : p.Epic) (f : Mor X Z)
    (h : p.ker ≤ f.ker) : p ≫ₐ hp.desc f h = f :=
  (hp.exists_desc f h).choose_spec

@[simp] theorem Epic.seq_desc_apply {p : Mor X Y} (hp : p.Epic) (f : Mor X Z)
    (h : p.ker ≤ f.ker) (x) : hp.desc f h (p x) = f x := by
  rw [← seq_apply, Epic.seq_desc]

theorem range_seq_le (f : Mor X Y) (g : Mor Y Z) : (f ≫ₐ g).range ≤ g.range :=
  range_le_iff.mpr fun _ => ⟨_, (seq_apply ..).symm⟩

theorem ker_le_seq (f : Mor X Y) (g : Mor Y Z) : f.ker ≤ (f ≫ₐ g).ker := by
  intro x (h : f x = 0)
  simp [h]

theorem Monic.ker_seq {g : Mor Y Z} (hg : g.Monic) (f : Mor X Y) :
    (f ≫ₐ g).ker = f.ker := Sb.ext fun _ => by simp [hg.eq_zero]

theorem Epic.range_seq {f : Mor X Y} (hf : f.Epic) (g : Mor Y Z) :
    (f ≫ₐ g).range = g.range := by
  refine le_antisymm (range_seq_le ..) (range_le_iff.mpr fun y => ?_)
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨x, by simp⟩

def Monic.iso {f : Mor X Z} {g : Mor Y Z} (hf : f.Monic) (hg : g.Monic)
    (e : f.range = g.range) : IsoA X Y where
  hom := hg.lift f (le_of_eq e)
  inv := hf.lift g (le_of_eq e.symm)
  hom_inv := hf.cancel.mp (by simp)
  inv_hom := hg.cancel.mp (by simp)

@[simp] theorem Monic.iso_hom {f : Mor X Z} {g : Mor Y Z} (hf : f.Monic) (hg : g.Monic)
    (e : f.range = g.range) : (hf.iso hg e).hom ≫ₐ g = f := hg.lift_seq _ (le_of_eq e)
@[simp] theorem Monic.iso_inv {f : Mor X Z} {g : Mor Y Z} (hf : f.Monic) (hg : g.Monic)
    (e : f.range = g.range) : (hf.iso hg e).inv ≫ₐ f = g := hf.lift_seq _ (le_of_eq e.symm)

def Epic.iso {f : Mor X Y} {g : Mor X Z} (hf : f.Epic) (hg : g.Epic)
    (e : f.ker = g.ker) : IsoA Y Z where
  hom := hf.desc g (le_of_eq e)
  inv := hg.desc f (le_of_eq e.symm)
  hom_inv := hf.cancel.mp (by rw [← seq_assoc, Epic.seq_desc, Epic.seq_desc, seq_aid])
  inv_hom := hg.cancel.mp (by rw [← seq_assoc, Epic.seq_desc, Epic.seq_desc, seq_aid])

@[simp] theorem Epic.iso_hom {f : Mor X Y} {g : Mor X Z} (hf : f.Epic) (hg : g.Epic)
    (e : f.ker = g.ker) : f ≫ₐ (hf.iso hg e).hom = g := hf.seq_desc _ (le_of_eq e)
@[simp] theorem Epic.iso_inv {f : Mor X Y} {g : Mor X Z} (hf : f.Epic) (hg : g.Epic)
    (e : f.ker = g.ker) : g ≫ₐ (hf.iso hg e).inv = f := hg.seq_desc _ (le_of_eq e.symm)

end Mor

namespace Sb

def lift (S : Sb Y) (f : Mor X Y) (h : f.range ≤ S) : Mor X S.obj :=
  S.incl_monic.lift f (by simpa using h)

@[simp] theorem lift_incl (S : Sb Y) (f : Mor X Y) (h : f.range ≤ S) :
    S.lift f h ≫ₐ S.incl = f := S.incl_monic.lift_seq ..

@[simp] theorem lift_incl_apply (S : Sb Y) (f : Mor X Y) (h : f.range ≤ S) (x) :
    S.incl (S.lift f h x) = f x := by rw [← Mor.seq_apply, lift_incl]

def desc (S : Sb X) (f : Mor X Y) (h : S ≤ f.ker) : Mor S.quot Y :=
  S.proj_epic.desc f (by simpa using h)

@[simp] theorem proj_desc (S : Sb X) (f : Mor X Y) (h : S ≤ f.ker) :
    S.proj ≫ₐ S.desc f h = f := S.proj_epic.seq_desc ..

@[simp] theorem proj_desc_apply (S : Sb X) (f : Mor X Y) (h : S ≤ f.ker) (x) :
    S.desc f h (S.proj x) = f x := by rw [← Mor.seq_apply, proj_desc]

end Sb

namespace ExactA

variable {i : Mor X Y} {p : Mor Y Z}

def lift (h : ExactA i p) (hi : i.Monic) (f : Mor W Y)
    (hf : f ≫ₐ p = 0) : Mor W X :=
  hi.lift f (by rw [h.range, Mor.range_le_ker_iff]; exact hf)

@[simp] theorem lift_seq (h : ExactA i p) (hi : i.Monic) (f : Mor W Y) (hf) :
    h.lift hi f hf ≫ₐ i = f := hi.lift_seq ..

def desc (h : ExactA i p) (hp : p.Epic) (f : Mor Y W)
    (hf : i ≫ₐ f = 0) : Mor Z W :=
  hp.desc f (by rw [← h.range, Mor.range_le_ker_iff]; exact hf)

@[simp] theorem seq_desc (h : ExactA i p) (hp : p.Epic) (f : Mor Y W) (hf) :
    p ≫ₐ h.desc hp f hf = f := hp.seq_desc ..

end ExactA

namespace Mor

def factor (f : Mor X Y) : Mor X f.range.obj :=
  f.range.lift f le_rfl

@[simp] theorem factor_incl (f : Mor X Y) : f.factor ≫ₐ f.range.incl = f := Sb.lift_incl ..

@[simp] theorem factor_incl_apply (f : Mor X Y) (x) : f.range.incl (f.factor x) = f x := by
  rw [← seq_apply, factor_incl]

@[simp] theorem ker_factor (f : Mor X Y) : f.factor.ker = f.ker := by
  rw [← f.range.incl_monic.ker_seq, factor_incl]

theorem factor_epic (f : Mor X Y) : f.factor.Epic := by
  intro y
  obtain ⟨x, hx⟩ := f.range.incl_mem y
  exact ⟨x, f.range.incl_monic (by simpa using hx)⟩

theorem short_factor (f : Mor X Y) : ShortExactA f.ker.incl f.factor where
  monic := Sb.incl_monic _
  exact := ExactA.iff_range.mpr (by simp)
  epic := f.factor_epic

def quotKerIsoRange (f : Mor X Y) : IsoA f.ker.quot f.range.obj :=
  f.ker.proj_epic.iso f.factor_epic (by simp)

@[simp] theorem proj_quotKerIsoRange (f : Mor X Y) : f.ker.proj ≫ₐ f.quotKerIsoRange.hom =
    f.factor := Epic.iso_hom ..

@[expose]
def Sends (f : Mor X Y) (S : Sb X) (T : Sb Y) : Prop :=
  ∀ ⦃x⦄, x ∈ S → f x ∈ T

variable {f : Mor X Y} {g : Mor Y Z} {S : Sb X} {T : Sb Y} {U : Sb Z}

theorem sends_iff_pull : f.Sends S T ↔ S ≤ f.pull T := .rfl

theorem sends_iff_push : f.Sends S T ↔ f.push S ≤ T := by
  constructor
  · rintro h _ ⟨x,hx,rfl⟩; exact h hx
  · exact fun h x hx => h ⟨x,hx,rfl⟩

theorem sends_aid_iff {S' : Sb X} : (aid X).Sends S S' ↔ S ≤ S' := by
  simp only [Sends, aid_apply]
  rfl

theorem Sends.seq (hf : f.Sends S T) (hg : g.Sends T U) : (f ≫ₐ g).Sends S U :=
  fun _ hx => by rw [seq_apply]; exact hg (hf hx)

namespace Sends

def restrict (h : f.Sends S T) : Mor S.obj T.obj :=
  T.lift (S.incl ≫ₐ f) (range_le_iff.mpr fun x => by rw [seq_apply]; exact h (S.incl_mem x))

@[simp] theorem restrict_incl (h : f.Sends S T) :
    h.restrict ≫ₐ T.incl = S.incl ≫ₐ f := Sb.lift_incl ..

@[simp] theorem restrict_incl_apply (h : f.Sends S T) (x) :
    T.incl (h.restrict x) = f (S.incl x) := by rw [← seq_apply, restrict_incl, seq_apply]

theorem restrict_seq (h : f.Sends S T) (k : g.Sends T U) :
    (h.seq k).restrict = h.restrict ≫ₐ k.restrict := by
  apply U.incl_monic.cancel.mp
  rw [restrict_incl, seq_assoc, restrict_incl, ← seq_assoc h.restrict, restrict_incl, seq_assoc]

@[simp] theorem restrict_aid (h : (aid X).Sends S S) :
    h.restrict = aid _ := S.incl_monic.cancel.mp (by simp)

def onQuot (h : f.Sends S T) : Mor S.quot T.quot :=
  S.desc (f ≫ₐ T.proj) (fun _ hx => by
    rw [mem_ker, seq_apply, Sb.proj_eq_zero]
    exact h hx)

@[simp] theorem proj_onQuot (h : f.Sends S T) :
    S.proj ≫ₐ h.onQuot = f ≫ₐ T.proj := Sb.proj_desc ..

@[simp] theorem proj_onQuot_apply (h : f.Sends S T) (x) :
    h.onQuot (S.proj x) = T.proj (f x) := by rw [← seq_apply, proj_onQuot, seq_apply]

theorem onQuot_seq (h : f.Sends S T) (k : g.Sends T U) :
    (h.seq k).onQuot = h.onQuot ≫ₐ k.onQuot := by
  apply S.proj_epic.cancel.mp
  rw [proj_onQuot, ← seq_assoc, proj_onQuot, seq_assoc, seq_assoc, proj_onQuot]

@[simp] theorem onQuot_aid (h : (aid X).Sends S S) :
    h.onQuot = aid _ := S.proj_epic.cancel.mp (by simp)

end Sends
end Mor

namespace Sb

def ofLE {S T : Sb X} (h : S ≤ T) : Mor S.obj T.obj :=
  (Mor.sends_aid_iff.mpr h).restrict

def quotOfLE {S T : Sb X} (h : S ≤ T) : Mor S.quot T.quot :=
  (Mor.sends_aid_iff.mpr h).onQuot

@[simp] theorem ofLE_incl {S T : Sb X} (h : S ≤ T) :
    ofLE h ≫ₐ T.incl = S.incl := by simp [ofLE]

@[simp] theorem proj_quotOfLE {S T : Sb X} (h : S ≤ T) :
    S.proj ≫ₐ quotOfLE h = T.proj := by simp [quotOfLE]

theorem ofLE_monic {S T : Sb X} (h : S ≤ T) : (ofLE h).Monic :=
  Mor.Monic.of_seq (g := T.incl) (by rw [ofLE_incl]; exact S.incl_monic)

theorem quotOfLE_epic {S T : Sb X} (h : S ≤ T) : (quotOfLE h).Epic :=
  Mor.Epic.of_seq (f := S.proj) (by rw [proj_quotOfLE]; exact T.proj_epic)

end Sb
end OAI.NumberTheory.Langlands
