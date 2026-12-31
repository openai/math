module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sash.Action
public import OAI.NumberTheory.Langlands.BL.BLBT

/-! # Sash subobjects, length and rank -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open BL
open scoped Ac

variable {C : Ac} [Abel C] [Tau C] {B D E : FB C}

namespace Sash

variable (p : Sash B) {L M : BL B} {x : Tube B}

def lift (A : Sb p.obj) : BL B := p.layer.lift A

def cut (M : BL B) : Sb p.obj := p.layer.sb (show p.top ⊓ M ≤ p.top from inf_le_left)

variable {A : Sb p.obj}

theorem mem_lift : x ∈ p.lift A ↔ x ∈ p.top ∧ p.cl x ∈ A := Iff.rfl
theorem low (A) : p.top ⊓ p.bot ≤ p.lift A := p.layer.inf_le_lift A
theorem high (A) : p.lift A ≤ p.top := p.layer.lift_le A

theorem lift_le {A A' : Sb p.obj} : p.lift A ≤ p.lift A' ↔ A ≤ A' :=
  p.layer.lift_le_lift

@[simp] theorem lift_top : p.lift ⊤ = p.top :=
  BL.ext fun _ => ⟨fun h => h.1, fun h => ⟨h,trivial⟩⟩

@[simp] theorem lift_bot : p.lift ⊥ = p.top ⊓ p.bot := by
  refine le_antisymm ?_ (p.low ⊥)
  rintro x ⟨hx,hx'⟩
  exact ⟨hx, (p.ker hx).mp (Sb.mem_bot.mp hx')⟩

@[simp] theorem lift_inf (S T) : p.lift (S ⊓ T) = p.lift S ⊓ p.lift T :=
  BL.ext fun _ => ⟨fun h => ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩, fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem mem_cut (a : El p.obj) : a ∈ p.cut M ↔ ∃ x ∈ p.top ⊓ M, p.cl x = a := by
  let Q := BL.layer (p.top ⊓ M) p.bot
  have e {x} (hx : x ∈ p.top ⊓ M) :
      p.layer.embed Q inf_le_left (Q.cl x) = p.cl x :=
    p.layer.embed_cl Q _ hx
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Q.onto z
    exact ⟨x,hx,(e hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,e hx⟩

theorem cut_le : p.cut M ≤ A ↔ p.top ⊓ M ≤ p.lift A := by
  constructor
  · exact fun h x hx => ⟨hx.1,h ((p.mem_cut _).mpr ⟨x,hx,rfl⟩)⟩
  · intro h a ha
    obtain ⟨x,hx,rfl⟩ := (p.mem_cut _).mp ha
    exact (h hx).2

theorem cut_mono (h : L ≤ M) : p.cut L ≤ p.cut M :=
  (p.cut_le.mpr ((inf_le_inf le_rfl h).trans (p.cut_le.mp le_rfl)))

theorem cl_mem_cut (hl : p.top ⊓ p.bot ≤ M) (hx : x ∈ p.top) :
    p.cl x ∈ p.cut M ↔ x ∈ M := by
  have : p.cl x ∈ p.cut M ↔ x ∈ p.top ⊓ M :=
    p.layer.mem_sb _ (le_inf inf_le_left hl) hx
  rw [this,mem_inf,and_iff_right hx]

theorem lift_cut (hl : p.top ⊓ p.bot ≤ M) (hu : M ≤ p.top) : p.lift (p.cut M) = M :=
  BL.ext fun _ => ⟨fun hx => (p.cl_mem_cut hl hx.1).mp hx.2,
    fun hx => ⟨hu hx, (p.cl_mem_cut hl (hu hx)).mpr hx⟩⟩

@[simp] theorem cut_lift (S) : p.cut (p.lift S) = S :=
  le_antisymm (p.cut_le.mpr inf_le_right) (p.lift_le.mp (p.lift_cut (p.low S) (p.high S)).ge)

@[simp] theorem lift_sup (S T) : p.lift (S ⊔ T) = p.lift S ⊔ p.lift T := by
  have h := p.lift_cut ((p.low S).trans le_sup_left) (sup_le (p.high S) (p.high T))
  refine le_antisymm (?_ : _ ≤ p.lift S ⊔ p.lift T)
    (sup_le (p.lift_le.mpr le_sup_left) (p.lift_le.mpr le_sup_right))
  rw [← h, p.lift_le]
  exact sup_le (p.lift_le.mp (h.ge.trans' le_sup_left)) (p.lift_le.mp (h.ge.trans' le_sup_right))

theorem cut_sup (hl : L ≤ p.top) (hm : M ≤ p.top) :
    p.cut (L ⊔ M) = p.cut L ⊔ p.cut M := by
  refine le_antisymm (p.cut_le.mpr (inf_le_right.trans (sup_le ?_ ?_)))
    (sup_le (p.cut_mono le_sup_left) (p.cut_mono le_sup_right))
  · exact (le_inf hl le_rfl).trans (p.cut_le.mp le_sup_left)
  · exact (le_inf hm le_rfl).trans (p.cut_le.mp le_sup_right)

variable [Measured C]

theorem len_obj : len C p.obj = gap p.top p.bot := by
  rw [gap_eq_bGap]
  exact ((len C).eq_layer p.layer).symm

theorem rk_cut (M) : rk (p.cut M) = gap (p.top ⊓ M) p.bot := by
  rw [gap_eq_bGap]
  exact (len C).layer_sb p.layer _

theorem rk_lift (S) : rk (p.lift S) = rk S + rk (p.top ⊓ p.bot) := by
  have he : p.lift S ⊓ p.bot = p.top ⊓ p.bot :=
    le_antisymm (inf_le_inf (p.high S) le_rfl) (le_inf (p.low S) inf_le_right)
  have h := p.rk_cut (p.lift S)
  rw [inf_eq_right.mpr (p.high S), gap, he, p.cut_lift] at h
  rw [h, sub_add_cancel]

theorem gap_lift (S T) : gap (p.lift S) (p.lift T) = gap S T := by
  rw [gap,gap,← p.lift_inf,p.rk_lift,p.rk_lift,add_sub_add_right_eq_sub]

theorem colength (hl : p.top ⊓ p.bot ≤ M) (hu : M ≤ p.top) :
    gap ⊤ (p.cut M) = gap p.top M := by
  rw [← p.gap_lift, p.lift_cut hl hu, lift_top]

variable {p} {q : Sash B}

omit [Measured C] in
theorem Includes.range (h : p.Includes q) : (p.inc q).range = q.cut p.top := by
  refine Sb.ext fun z => ?_
  rw [Mor.mem_range, q.mem_cut]
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨x,hx,rfl⟩ := p.onto a
    exact ⟨x,⟨h.top hx,hx⟩,(h.inc_cl hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,h.inc_cl hx.2⟩

theorem Includes.rank (h : p.Includes q) : (len C).rk (p.inc q) = gap p.top q.bot := by
  change rk (p.inc q).range = _
  rw [h.range, rk_cut, inf_eq_right.mpr]
  exact fun _ hx => h.top hx

theorem Includes.corank (h : p.Includes q) :
    len C q.obj - (len C).rk (p.inc q) ≤ gap q.top p.top := by
  rw [h.rank,q.len_obj,sub_le_iff_le_add]
  exact gap_triangle ..

theorem Includes.nullity (h : p.Includes q) :
    len C p.obj - (len C).rk (p.inc q) ≤ gap q.bot p.bot := by
  rw [h.rank,p.len_obj,sub_le_iff_le_add']
  exact gap_triangle ..

end Sash
end OAI.NumberTheory.Langlands.LatticeModifications
