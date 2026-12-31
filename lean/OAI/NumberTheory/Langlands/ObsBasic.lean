module

public import OAI.NumberTheory.Langlands.ObsDefs
public import OAI.NumberTheory.Langlands.PP.CutsBasic
public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Basic properties of specialization

Preservation of split structure from incidence. Gap, distance estimates.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {X Y : C}

namespace SpMap

section

variable {S T U : RawPP C}

theorem ext {a b : SpMap S T}
    (h : ∀ {X} (p : S.pred X), a.sp p = b.sp p) : a = b := by
  have : @a.sp = @b.sp := funext fun _ => funext h
  cases a; cases b; congr

/-- Identity specialization. -/
protected def id (S : RawPP C) : SpMap S S where
  sp p := p
  sp_top := rfl
  sp_bot := rfl
  inc _ _ _ h := h

/-- Composition of specializations. -/
def comp (b : SpMap T U) (a : SpMap S T) : SpMap S U where
  sp p := b.sp (a.sp p)
  sp_top := by simp
  sp_bot := by simp
  inc f _ _ h := b.inc f (a.inc f h)

@[simp] theorem id_sp (p : S.pred X) : (SpMap.id S).sp p = p := rfl

@[simp] theorem comp_sp (b : SpMap T U) (a : SpMap S T) (p : S.pred X) :
    (b.comp a).sp p = b.sp (a.sp p) := rfl

end

variable {S T : PP C} (a : SpMap S.toRawPP T.toRawPP)

theorem mono : Monotone (a.sp (X := X)) := by
  intro p q h
  simpa using a.inc (aid X) (p := p) (q := q) (by simpa using h)

theorem sp_inf_le (p q : S.pred X) :
    a.sp (p ⊓ q) ≤ a.sp p ⊓ a.sp q :=
  le_inf (a.mono inf_le_left) (a.mono inf_le_right)

theorem le_sp_sup (p q : S.pred X) :
    a.sp p ⊔ a.sp q ≤ a.sp (p ⊔ q) :=
  sup_le (a.mono le_sup_left) (a.mono le_sup_right)

theorem le_sp_map (f : Mor X Y) (p) :
    T.map f (a.sp p) ≤ a.sp (S.map f p) :=
  a.inc f le_rfl

theorem sp_pre_le (f : Mor X Y) (q) :
    a.sp (S.pre f q) ≤ T.pre f (a.sp q) :=
  T.map_le_iff.mp (a.inc f (S.map_pre_le _ _))

/-- Direct image by a split mono. -/
theorem sp_map_of_split (f : Mor X Y) (g : Mor Y X) (h : f ≫ₐ g = aid X) (p) :
    a.sp (S.map f p) = T.map f (a.sp p) := by
  refine le_antisymm ?_ (a.le_sp_map _ _)
  have pull : T.map g (a.sp (S.map f p)) ≤ a.sp p :=
    a.inc g (by rw [← S.map_seq, h, S.map_aid])
  have ann : S.map ((g ≫ₐ f) - aid Y) (S.map f p) ≤ ⊥ := by
    rw [S.map_le_iff, S.map_le_iff]
    simp only [pp_chase]
    intro x _
    rw [← S.model.act_seq f g, h, S.model.act_aid, sub_self]
  have ker := T.map_le_iff.mp (a.inc _ ann)
  rw [a.sp_bot] at ker
  simp only [pp_chase] at ker ⊢
  intro x hx
  exact ⟨_, T.model.mono pull (T.model.map_mem g hx), sub_eq_zero.mp (ker x hx)⟩

/-- Preimage by a split epi. -/
theorem sp_pre_of_split (f : Mor X Y) (g : Mor Y X) (h : g ≫ₐ f = aid Y) (q) :
    a.sp (S.pre f q) = T.pre f (a.sp q) := by
  refine le_antisymm (a.sp_pre_le _ _) ?_
  have push : T.map g (a.sp q) ≤ a.sp (S.pre f q) :=
    a.inc g (S.map_le_iff.mp (by rw [← S.map_seq, h, S.map_aid]))
  have ann : S.map (aid X - (f ≫ₐ g)) ⊤ ≤ S.pre f q := by
    rw [S.map_le_iff]
    simp only [pp_chase]
    intro x _
    rw [← S.model.act_seq g f, h, S.model.act_aid, sub_self]
    exact S.model.zero_mem _
  have keep := a.inc _ ann
  rw [a.sp_top, T.map_le_iff] at keep
  simp only [pp_chase] at keep ⊢
  intro x hx
  have hm := T.model.add_mem (keep x trivial)
    (T.model.mono push (T.model.map_mem g hx))
  rwa [sub_add_cancel] at hm

@[simp] theorem sp_map_iso (e : IsoA X Y) (p) :
    a.sp (S.map e.hom p) = T.map e.hom (a.sp p) :=
  a.sp_map_of_split _ _ e.hom_inv _

@[simp] theorem sp_pre_iso (e : IsoA X Y) (q) :
    a.sp (S.pre e.hom q) = T.pre e.hom (a.sp q) :=
  a.sp_pre_of_split _ _ e.inv_hom _

@[simp] theorem sp_graph (f : Mor X Y) :
    a.sp (S.graph f) = T.graph f := by
  unfold RawPP.graph
  rw [a.sp_map_of_split _ _ (bip.lift_fst _ _), a.sp_top]

private theorem prod_eq (p : S.pred X) (q : S.pred Y) :
    S.prod p q = S.map bip.inl p ⊔ S.map bip.inr q := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · simp only [pp_chase]; grind
  · rw [S.map_le_iff]
    simp [pp_chase]
  · rw [S.map_le_iff]
    simp [pp_chase]

@[simp] theorem sp_prod (p : S.pred X) (q : S.pred Y) :
    a.sp (S.prod p q) = T.prod (a.sp p) (a.sp q) := by
  apply le_antisymm
  · exact (a.sp_inf_le ..).trans (inf_le_inf (a.sp_pre_le ..) (a.sp_pre_le ..))
  · rw [prod_eq, prod_eq]
    exact (sup_le_sup (a.le_sp_map ..) (a.le_sp_map ..)).trans (a.le_sp_sup ..)

namespace Scales

variable {a}
variable {G : Type} [Ring G] [PartialOrder G] [IsOrderedAddMonoid G]
  {L : S.Length G} {M : T.Length G} {s : G}

theorem gap_le (h : a.Scales L M s) (hm : M.Mono) (p q : S.pred X) :
    M.gap (a.sp p) (a.sp q) ≤ s * L.gap p q := by
  unfold RawPP.Length.gap
  rw [mul_sub, ← h, ← h]
  exact sub_le_sub le_rfl (hm (a.sp_inf_le ..))

theorem dist_le (h : a.Scales L M s) (hm : M.Mono) (p q : S.pred X) :
    M.dist (a.sp p) (a.sp q) ≤ s * L.dist p q := by
  unfold RawPP.Length.dist
  rw [mul_sub, ← h, ← h]
  exact sub_le_sub (hm (a.le_sp_sup ..)) (hm (a.sp_inf_le ..))

end Scales
end SpMap

namespace RawPP.Hom

/-- A PP homomorphism in particular preserves incidence. -/
def toSpMap {S T : RawPP C} (h : S.Hom T) : SpMap S T where
  sp p := h p
  sp_bot := h.app_bot
  sp_top := h.app_top
  inc f p _ e := (h.app_map f p).symm.trans_le (h.mono e)

@[simp] theorem toSpMap_sp {S T : RawPP C} (h : S.Hom T) (p : S.pred X) :
    h.toSpMap.sp p = h p := rfl

end RawPP.Hom

namespace Obs

variable {G : Type}

section
variable [AddCommGroup G] [PartialOrder G] [Mul G] {S T : RankPP C G}

theorem ext {a b : Obs S T} (hs : a.scale = b.scale)
    (h : ∀ {X} (p : S.pred X), a.sp p = b.sp p) : a = b := by
  have := SpMap.ext h
  cases a; cases b
  cases this; cases hs; rfl

theorem scales (a : Obs S T) : a.Scales S.len T.len a.scale := fun p => a.len p

end

variable [Ring G] [PartialOrder G] {S T U : RankPP C G}

section
variable [IsOrderedAddMonoid G]

theorem gap_le (a : Obs S T) (p q : S.pred X) :
    T.len.gap (a.sp p) (a.sp q) ≤ a.scale * S.len.gap p q :=
  (@a.scales).gap_le
    (fun _ _ _ h => h.eq_or_lt.elim (by rintro rfl; exact le_rfl) (fun h => (T.strict h).le)) p q

theorem dist_le (a : Obs S T) (p q : S.pred X) :
    T.len.dist (a.sp p) (a.sp q) ≤ a.scale * S.len.dist p q :=
  (@a.scales).dist_le
    (fun _ _ _ h => h.eq_or_lt.elim (by rintro rfl; exact le_rfl) (fun h => (T.strict h).le)) p q

end

variable [IsOrderedRing G]

/-- Identity observation. -/
protected def id (S : RankPP C G) : Obs S S where
  toSpMap := .id _
  scale := 1
  nonneg := zero_le_one
  len _ := (one_mul _).symm

/-- Composition of observations. -/
def comp (b : Obs T U) (a : Obs S T) : Obs S U where
  toSpMap := b.toSpMap.comp a.toSpMap
  scale := b.scale * a.scale
  nonneg := mul_nonneg b.nonneg a.nonneg
  len p := by rw [SpMap.comp_sp, b.len, a.len, mul_assoc]

@[simp] theorem id_scale (S : RankPP C G) : (Obs.id S).scale = 1 := rfl

@[simp] theorem id_sp (p : S.pred X) : (Obs.id S).sp p = p := rfl

@[simp] theorem comp_scale (b : Obs T U) (a : Obs S T) :
    (b.comp a).scale = b.scale * a.scale := rfl

@[simp] theorem comp_sp (b : Obs T U) (a : Obs S T) (p : S.pred X) :
    (b.comp a).sp p = b.sp (a.sp p) := rfl

end Obs
end OAI.NumberTheory.Langlands
