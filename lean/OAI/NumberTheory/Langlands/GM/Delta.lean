module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.Langlands.GM.Prefix
public import OAI.NumberTheory.Langlands.GM.WingTri
import OAI.NumberTheory.Langlands.GM.ZRoot

/-!
# Regular leading coefficient for each dominant weight
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

open LAG

structure Delta (w : Weight G) (f : Aˣ → ℂ) : Prop where
  reg : Regular ℂ f
  cell : ∀ l ∈ DownWing G, ∀ t : Tor G, ∀ u ∈ UpWing G, f (l * torPoint t * u) = t w

lemma Delta.one {w : Weight G} {f} (hf : Delta w f) : f 1 = 1 := by
  simpa using hf.cell 1 (DownWing G).one_mem 1 1 (UpWing G).one_mem

lemma regdet {f : Aˣ → Matrix J J ℂ} (hf : ∀ i j, Regular ℂ fun x => f x i j) :
    Regular ℂ fun x => (f x).det := by
  simp only [det_apply']
  exact regular_finset_sum fun _ _ => regular_const.mul (regular_finset_prod fun _ _ => hf ..)

lemma delta_block {s : Finset ι}
    (h : ∀ i j, Pos (eps G i - eps G j) → j ∈ s → i ∈ s) :
    Delta (∑ i ∈ s, eps G i) (fun g => (block s g.val).det) := by
  refine ⟨regdet (fun i j => (regular_gl_iff.mp regular_id).1 i.val j.val), ?_⟩
  intro l hl t u hu
  have ht : Pattern (fun i j => j ∈ s → i ∈ s) (torPoint t).val := by
    intro i j e
    by_cases he : i = j
    · exact he ▸ id
    · simp [val_torPoint, he] at e
  have bt : block s (torPoint t).val = diagonal (fun i : s => t (eps G i)) := by
    ext i j
    by_cases he : i.val = j.val
    · obtain rfl := Subtype.ext he
      simp [block,val_torPoint]
    · simp [block,val_torPoint,he,show i ≠ j from fun e => he (by rw [e])]
  rw [Units.val_mul, Units.val_mul, block_mul _ _ _ (up_prefix hu h), block_mul _ _ _ ht,
    det_mul, det_mul, block_det_one _ (down_tri_neg hl), block_det_one _ (up_tri hu),
    one_mul, mul_one, bt, det_diagonal, ac_sum]
  exact s.prod_attach (fun i => t (eps G i))

lemma delta_inverse (G : Subgroup Aˣ) :
    Delta (-∑ i, eps G i) (fun g => g⁻¹.val.det) := by
  refine ⟨regdet (regular_gl_iff.mp regular_id).2, ?_⟩
  intro l hl t u hu
  have hl' := down_tri_neg ((DownWing G).inv_mem hl)
  have hu' := up_tri ((UpWing G).inv_mem hu)
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, ← map_inv, Units.val_mul, Units.val_mul,
    det_mul, det_mul, hl'.det_one, hu'.det_one, val_torPoint, det_diagonal, mul_one, one_mul,
    ← ac_sum]
  rfl

lemma OrderedRows.delta {m} (h : OrderedRows G m) : ∃ f, Delta (wtInt G m) f := by
  refine OrderedRows.induct (fun w => ∃ f, Delta w f) (fun _ hs => ⟨_,delta_block hs⟩)
    ⟨_,delta_inverse G⟩ ?_ m h
  rintro v w ⟨f,hf⟩ ⟨g,hg⟩
  refine ⟨_, hf.reg.mul hg.reg, fun l hl t u hu => ?_⟩
  rw [hf.cell l hl t u hu, hg.cell l hl t u hu, t.map_add_eq_mul]

theorem Dominant.delta (hd : Diadem G) (pl : Placed G) {w : Weight G} (hw : Dominant w) :
    ∃ f, Delta w f := by
  obtain ⟨n,hn,m,hm,em⟩ := hw.rows
  obtain ⟨p,q,hp,hq,eq⟩ := diff_rows w
  have ep := sub_eq_iff_eq_add.mp eq
  obtain ⟨a,ha⟩ := hp.delta
  obtain ⟨b,hb⟩ := hq.delta
  obtain ⟨c,hc⟩ := hm.delta
  rw [ep] at ha
  rw [em] at hc
  have he : Set.EqOn (fun x => a x ^ n) (fun x => c x * b x ^ n) (Cell G) := by
    rintro _ ⟨l,hl,t,u,hu,rfl⟩
    dsimp only
    rw [ha.cell l hl t u hu, hb.cell l hl t u hu, hc.cell l hl t u hu,
      t.map_add_eq_mul, t.map_nsmul_eq_pow, mul_pow]
  obtain ⟨f,hf,ef⟩ := zroot_group pl.id_comp.closed zIrred_idComp ha.reg hb.reg hc.reg hn
    (by rw [hb.one]; exact one_ne_zero)
    (fun _ hx => (ha.reg.pow n).eqOn_zClosure (hc.reg.mul (hb.reg.pow n)) he (hd.cell_dense pl hx))
  refine ⟨f,hf,fun l hl t u hu => ?_⟩
  have e := ef _ (hd.cut.cell_comp ⟨l,hl,t,u,hu,rfl⟩)
  rw [ha.cell l hl t u hu,hb.cell l hl t u hu,t.map_add_eq_mul,mul_comm] at e
  exact mul_left_cancel₀ (tor_ne _ _) e.symm
