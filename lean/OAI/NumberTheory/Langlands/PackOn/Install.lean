module

public import OAI.NumberTheory.Langlands.Amplifier

import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Chart diagram

Installation from smaller to larger chart, and renaming. These are
embeddings of spectator systems; installation is transitive and natural
for renaming.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.PackOn

open scoped Ac

variable {N : Ac} [Tensor N] {S : Store} {B : ChartBook S}
  (K : PackOn B N) (P : WireSys N)
  {i j k : B.Chart} {X : N}

theorem prepend_hom (h : B.Split i j k) (X) :
    (K.prepend h X).hom = (tAssoc ..).inv ≫ₐ (K.join h).hom ▷ₐ X := rfl

theorem prepend_inv (h : B.Split i j k) (X) :
    (K.prepend h X).inv = (K.join h).inv ▷ₐ X ≫ₐ (tAssoc ..).hom := rfl

/-- Enlarge chart. -/
def installEmb (d : K.Small P.mass) (h : B.Split i j k) :
    (P.spectate _ (d j)).Emb (P.spectate _ (d k)) where
  app p := K.install P h p
  app_top := by
    intro X
    change K.install P h ⊤ = _
    rw [install, TensorPP.lcyl_top, P.toPP.map_hom_top]
  app_bot := by
    intro X
    change K.install P h ⊥ = _
    rw [install, TensorPP.lcyl_bot, P.toPP.map_bot]
  app_inf p q := by
    change K.install P h (_ ⊓ _) = _
    rw [install, TensorPP.lcyl_inf]
    exact (P.toPP.iso _).map_inf ..
  app_sup p q := by
    change K.install P h (_ ⊔ _) = _
    rw [install, TensorPP.lcyl_sup]
    exact P.toPP.map_sup ..
  app_map f p := by
    change K.install P h (P.map (_ ◁ₐ f) p) = P.map (_ ◁ₐ f) (K.install P h p)
    rw [install, install, TensorPP.lcyl_map, ← P.toPP.map_seq, ← P.toPP.map_seq]
    congr 1
    simp only [prepend_hom]
    strings
  app_pre f p := by
    change K.install P h (P.pre (_ ◁ₐ f) p) = P.pre (_ ◁ₐ f) (K.install P h p)
    rw [install, install, TensorPP.lcyl_pre, P.toPP.map_hom, P.toPP.map_hom,
      ← P.toPP.pre_seq, ← P.toPP.pre_seq]
    congr 1
    simp only [prepend_inv]
    strings
  rk_app p := by
    change rk (K.install P h p) = _
    rw [install, P.rk_map_hom, P.rk_lcyl, d, one_mul]
  app_cyl Y X p := by
    change K.install P h (P.ten.cyl12 Y p) = P.ten.cyl12 Y (K.install P h p)
    simp only [TensorPP.cyl12, install]
    rw [TensorPP.lcyl_map, TensorPP.lcyl_cyl_eq, TensorPP.cyl12, TensorPP.cyl_map]
    simp only [← P.toPP.map_seq]
    congr 1
    simp only [prepend_hom]
    strings

@[simp] theorem installEmb_apply (d : K.Small P.mass) (h : B.Split i j k)
    (p : P.pred (K.bat j ⊗ₒ X)) :
    K.installEmb P d h p = K.install P h p := rfl

theorem install_lcyl (h : B.Split i j k) (p : P.pred X) :
    K.install P h (P.ten.lcyl _ p) = P.ten.lcyl _ p := by
  rw [install, ← TensorPP.assoc_lcyl, ← P.toPP.map_seq]
  refine Eq.trans ?_ (P.ten.lcyl_iso (K.join h) p)
  congr 1
  rw [prepend_hom]
  strings

variable {m n : S.Move}

private def relIso (h : B.Sends m i j) (X) := (tRight X).iso (K.ren h)

/-- Rename chart. -/
def relocateEmb (d : K.Small P.mass) (h : B.Sends m i j) :
    (P.spectate _ (d i)).Emb (P.spectate _ (d j)) where
  app p := K.relocate P h p
  app_top := by exact P.toPP.map_hom_top (K.relIso h _)
  app_bot := by exact P.toPP.map_bot _
  app_inf := by exact (P.toPP.iso (K.relIso h _)).map_inf
  app_sup := by exact P.toPP.map_sup _
  rk_app := by exact P.rk_map_hom (K.relIso h _)
  app_map f p := by
    change P.map (_ ▷ₐ _) (P.map (_ ◁ₐ f) p) = P.map (_ ◁ₐ f) (P.map (_ ▷ₐ _) p)
    rw [← P.toPP.map_seq, ← P.toPP.map_seq]
    congr 1
    strings
  app_pre f p := by
    change P.map (K.relIso h _).hom (P.pre (_ ◁ₐ f) p) =
      P.pre (_ ◁ₐ f) (P.map (K.relIso h _).hom p)
    rw [P.toPP.map_hom, P.toPP.map_hom, ← P.toPP.pre_seq, ← P.toPP.pre_seq]
    congr 1
    dsimp only [relIso, AF.iso, tRight]
    strings
  app_cyl Y X p := by
    change P.map (_ ▷ₐ _) (P.ten.cyl12 Y p) = P.ten.cyl12 Y (P.map (_ ▷ₐ _) p)
    simp only [TensorPP.cyl12, TensorPP.cyl_map, ← P.toPP.map_seq]
    congr 1
    strings

theorem relocate_lcyl (h : B.Sends m i j) (p : P.pred X) :
    K.relocate P h (P.ten.lcyl _ p) = P.ten.lcyl _ p :=
  P.ten.lcyl_iso (K.ren h) p

@[simp]
theorem relocate_one (p : P.pred (K.bat i ⊗ₒ X)) :
    K.relocate P (B.sends_one i) p = p := by
  rw [relocate, K.ren_one]
  have e : aid (K.bat i) ▷ₐ X = aid _ := by strings
  rw [e, P.toPP.map_aid]

theorem relocate_relocate (h : B.Sends m i j) (g : B.Sends n j k)
    (p : P.pred (K.bat i ⊗ₒ X)) :
    K.relocate P g (K.relocate P h p) = K.relocate P (B.sends_mul h g) p := by
  simp only [relocate, ← P.toPP.map_seq]
  rw [← K.ren_seq h g]
  congr 1
  strings

theorem relocate_agree (h : B.Sends m i j) (g : B.Sends n i j)
    (e : S.Agree (B.loc i) m n) (p : P.pred (K.bat i ⊗ₒ X)) :
    K.relocate P h p = K.relocate P g p := by
  rw [relocate, relocate, K.ren_agree h g e]

theorem relocate_install {i' j' k'} (h : B.Split i j k)
    (hi : B.Sends m i i') (hj : B.Sends m j j') (hk : B.Sends m k k')
    (p : P.pred (K.bat j ⊗ₒ X)) :
    K.relocate P hk (K.install P h p) =
      K.install P (B.sends_split hi hj hk h) (K.relocate P hj p) := by
  simp only [relocate, install]
  rw [← P.ten.map_lcyl (K.ren hi), ← P.toPP.map_seq, ← P.toPP.map_seq]
  congr 1
  simp only [prepend_hom]
  trans (tAssoc ..).inv ≫ₐ ((K.join h).hom ≫ₐ (K.ren hk).hom) ▷ₐ X
  · strings
  rw [K.join_ren h hi hj hk]
  strings

theorem install_eq {i'} (h : B.Split i j k) (h' : B.Split i' j k)
    (p : P.pred (K.bat j ⊗ₒ X)) :
    K.install P h p = K.install P h' p := by
  have e : B.Sends 1 i i' := (B.sends_one i).trans (h.eq_diff.trans h'.eq_diff.symm)
  simpa only [relocate_one] using K.relocate_install P h e (B.sends_one _) (B.sends_one _) p

private theorem install_install_of {a b c ab bc abc}
    (h : B.Split b c bc) (g : B.Split a bc abc)
    (h' : B.Split a b ab) (g' : B.Split ab c abc)
    (p : P.pred (K.bat c ⊗ₒ X)) :
    K.install P g (K.install P h p) = K.install P g' p := by
  simp only [install, TensorPP.lcyl_map]
  rw [← TensorPP.assoc_lcyl, ← P.ten.lcyl_iso (K.join h')]
  simp only [← P.toPP.map_seq]
  congr 1
  symm
  simp only [prepend_hom]
  trans (tAssoc ..).inv ≫ₐ ((K.join h').hom ▷ₐ _ ≫ₐ (K.join g').hom) ▷ₐ X
  · strings
  rw [K.join_assoc h' g' h g]
  strings

theorem install_install {i' k' l} (h : B.Split i j k)
    (g : B.Split i' k k') (g' : B.Split l j k') (p : P.pred (K.bat j ⊗ₒ X)) :
    K.install P g (K.install P h p) = K.install P g' p := by
  obtain ⟨a, b⟩ := h.symm.split_assoc g.symm
  refine K.install_install_of P h g ?_ g' p
  unfold ChartBook.Split
  rw [g'.eq_diff.trans b.symm.eq_diff.symm]
  exact a.symm

theorem install_self (d : K.Small P.mass) (h : B.Split i j j)
    (p : P.pred (K.bat j ⊗ₒ X)) :
    K.install P h p = p :=
  (K.installEmb P d h).injective (K.install_install P h h h p)

/-- Install into a larger chart, using any prefix. -/
def put (h : B.loc i ≤ B.loc j) (p : P.pred (K.bat i ⊗ₒ X)) :
    P.pred (K.bat j ⊗ₒ X) :=
  K.install P (B.exists_prefix h).choose_spec p

def putEmb (d : K.Small P.mass) (h : B.loc i ≤ B.loc j) :
    (P.spectate _ (d i)).Emb (P.spectate _ (d j)) :=
  K.installEmb P d (B.exists_prefix h).choose_spec

theorem put_eq (h : B.Split i j k) (p : P.pred (K.bat j ⊗ₒ X)) :
    K.put P h.right_le p = K.install P h p :=
  K.install_eq P _ h p

theorem put_put (h : B.loc i ≤ B.loc j) (g : B.loc j ≤ B.loc k)
    (p : P.pred (K.bat i ⊗ₒ X)) :
    K.put P g (K.put P h p) = K.put P (h.trans g) p :=
  K.install_install P _ _ _ p

theorem relocate_put {i' j'} (h : B.loc i ≤ B.loc j)
    (hi : B.Sends m i i') (hj : B.Sends m j j')
    (h' : B.loc i' ≤ B.loc j') (p : P.pred (K.bat i ⊗ₒ X)) :
    K.relocate P hj (K.put P h p) =
      K.put P h' (K.relocate P hi p) := by
  obtain ⟨l, s⟩ := B.exists_prefix h
  obtain ⟨l', hl⟩ := B.exists_sends m l
  rw [put_eq _ _ s, relocate_install _ _ s hl hi hj]
  exact (K.put_eq P ..).symm

end OAI.NumberTheory.Langlands.PackOn
