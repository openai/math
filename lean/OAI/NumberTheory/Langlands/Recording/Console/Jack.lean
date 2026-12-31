module

public import OAI.NumberTheory.Langlands.Recording.Console.Patch

/-! Two channels. Reason by rows, i.e. inputs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open CategoryTheory.Langlands

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
    (A : Room I C)

def hi : A.Arr A.twice := fun _ _ => bip.inl ▷ₐ _

def lo : A.Arr A.twice := fun _ _ => bip.inr ▷ₐ _

def outH : A.twice.Arr A := fun _ _ => bip.fst ▷ₐ _

def outL : A.twice.Arr A := fun _ _ => bip.snd ▷ₐ _

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem hi_outH : hi A ≫ₛ outH A = A.id := by
  funext i j
  simp [chain_apply, hi, outH, Room.id, Room.twice, tMap_seq_tMap]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem hi_outL : hi A ≫ₛ outL A = 0 := by
  funext i j
  simp [chain_apply, hi, outL, Room.twice, tMap_seq_tMap]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem lo_outH : lo A ≫ₛ outH A = 0 := by
  funext i j
  simp [chain_apply, lo, outH, Room.twice, tMap_seq_tMap]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem lo_outL : lo A ≫ₛ outL A = A.id := by
  funext i j
  simp [chain_apply, lo, outL, Room.id, Room.twice, tMap_seq_tMap]

theorem total : outH A ≫ₛ hi A + outL A ≫ₛ lo A = A.twice.id := by
  funext i j
  exact (tRight (A.right j)).map_bip_total (A.left i) (A.left i)

variable {A} {B D : Room I C}

theorem rows {f g : A.twice.Arr B}
    (h : hi A ≫ₛ f = hi A ≫ₛ g)
    (l : lo A ≫ₛ f = lo A ≫ₛ g) : f = g := by
  rw [← id_chain f, ← id_chain g, ← total, add_chain, add_chain]
  simp only [assoc,h,l]

def diag (f g : A.Arr B) : A.twice.Arr B.twice :=
  outH A ≫ₛ f ≫ₛ hi B + outL A ≫ₛ g ≫ₛ lo B

theorem shear_eq (f : A.End) :
    A.shear f = A.twice.id + outL A ≫ₛ f ≫ₛ hi A := rfl

@[simp] theorem hi_diag (f g : A.Arr B) : hi A ≫ₛ diag f g = f ≫ₛ hi B := by
  simp [diag,chain_add, ← assoc]

@[simp] theorem lo_diag (f g : A.Arr B) : lo A ≫ₛ diag f g = g ≫ₛ lo B := by
  simp [diag,chain_add, ← assoc]

@[simp] theorem hi_shear (f : A.End) : hi A ≫ₛ A.shear f = hi A := by
  simp [shear_eq, chain_add, ← assoc]

@[simp] theorem lo_shear (f : A.End) : lo A ≫ₛ A.shear f = lo A + f ≫ₛ hi A := by
  simp [shear_eq, chain_add, ← assoc]

@[simp] theorem hi_diag_chain (f g : A.Arr B) (k : B.twice.Arr D) :
    hi A ≫ₛ diag f g ≫ₛ k = f ≫ₛ hi B ≫ₛ k := by simp [← assoc]

@[simp] theorem lo_diag_chain (f g : A.Arr B) (k : B.twice.Arr D) :
    lo A ≫ₛ diag f g ≫ₛ k = g ≫ₛ lo B ≫ₛ k := by simp [← assoc]

@[simp] theorem hi_shear_chain (f : A.End) (k : A.twice.Arr D) :
    hi A ≫ₛ A.shear f ≫ₛ k = hi A ≫ₛ k := by simp [← assoc]

@[simp] theorem lo_shear_chain (f : A.End) (k : A.twice.Arr D) :
    lo A ≫ₛ A.shear f ≫ₛ k = lo A ≫ₛ k + f ≫ₛ hi A ≫ₛ k := by simp [← assoc,add_chain]

theorem diag_chain (f g : A.Arr B) (a b : B.Arr D) :
    diag f g ≫ₛ diag a b = diag (f ≫ₛ a) (g ≫ₛ b) := by apply rows <;> simp

@[simp] theorem diag_id : diag A.id A.id = A.twice.id := by apply rows <;> simp

theorem shear_chain (f g : A.End) :
    A.shear f ≫ₛ A.shear g = A.shear (g + f) := by
  apply rows
  · simp
  · simp [add_chain,add_assoc]

@[simp] theorem shear_zero : A.shear 0 = A.twice.id := by simp [shear_eq]

theorem auto_shear (f : A.End) : A.twice.Auto (A.shear f) :=
  Back.auto (g := A.shear (-f)) ⟨by simp [shear_chain],by simp [shear_chain]⟩

theorem Back.diag {f g u v : A.End} (h : Back f u) (l : Back g v) :
    Back (Console.diag f g) (Console.diag u v) :=
  ⟨by rw [diag_chain,h.1,l.1,diag_id],by rw [diag_chain,h.2,l.2,diag_id]⟩

/-- Shear of a product. -/
theorem sandwich {a b c d : A.End} (h : Back a c) (l : Back b d) (f : A.End) :
    A.shear (b ≫ₛ f ≫ₛ c) = diag a b ≫ₛ A.shear f ≫ₛ diag c d := by
  apply rows
  · simp
    rw [← assoc,h.1,id_chain]
  · simp [chain_add]
    rw [← assoc b d,l.1,id_chain]

theorem Local.shear {f : A.End} (h : Local f) : Local (A.shear f) := by
  obtain ⟨l,rfl⟩ := h
  refine ⟨fun i => aid _ + bip.snd ≫ₐ l i ≫ₐ bip.inl, ?_⟩
  funext i j
  simp [Room.ofLeft,Room.shear,Room.twice,add_tMap,tMap_seq_tMap]

theorem Local.diag {f g : A.End} (h : Local f) (k : Local g) :
    Local (Console.diag f g) := by
  obtain ⟨l,rfl⟩ := h
  obtain ⟨m,rfl⟩ := k
  refine ⟨fun i => bip.fst ≫ₐ l i ≫ₐ bip.inl + bip.snd ≫ₐ m i ≫ₐ bip.inr, ?_⟩
  funext i j
  simp only [Console.diag,Pi.add_apply,chain_apply]
  simp [hi,lo,outH,outL,Room.ofLeft,Room.twice,add_tMap,tMap_seq_tMap]
  rfl

def rot (A : Room I C) : A.twice.End := outL A ≫ₛ hi A - outH A ≫ₛ lo A

@[simp] theorem hi_rot : hi A ≫ₛ rot A = -lo A := by simp [rot,chain_sub, ← assoc]

@[simp] theorem lo_rot : lo A ≫ₛ rot A = hi A := by simp [rot,chain_sub, ← assoc]

@[simp] theorem hi_rot_chain (k : A.twice.Arr D) :
    hi A ≫ₛ rot A ≫ₛ k = -(lo A ≫ₛ k) := by simp [← assoc]

@[simp] theorem lo_rot_chain (k : A.twice.Arr D) :
    lo A ≫ₛ rot A ≫ₛ k = hi A ≫ₛ k := by simp [← assoc]

theorem back_rot : Back (rot A) (-rot A) := by
  constructor
  · rw [chain_neg]
    apply rows <;> simp
  · rw [neg_chain]
    apply rows <;> simp

theorem local_rot : Local (rot A) := by
  refine ⟨fun _ => bip.snd ≫ₐ bip.inl - bip.fst ≫ₐ bip.inr, ?_⟩
  funext i j
  simp only [rot,Pi.sub_apply,chain_apply]
  simp [hi,lo,outH,outL,Room.ofLeft,Room.twice,sub_tMap,tMap_seq_tMap]
  rfl

theorem Local.neg {f : A.End} (h : Local f) : Local (-f) := by
  obtain ⟨l,rfl⟩ := h
  refine ⟨fun i => -l i, ?_⟩
  funext i j
  simp [Room.ofLeft,neg_tMap]

end OAI.NumberTheory.Langlands.Recording.Console
