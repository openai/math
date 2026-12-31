module

public import OAI.NumberTheory.Langlands.Law.Swap.Defs
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-! # Defect inequalities -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap
open scoped Ac

variable {A : Ac.{0}} [Abel A] [Measured A]
local notation "ν" => Length.sb (len A)
variable {X Y : A} (U V W : Sb X)

/-- One-sided distance (excess of U over V). -/
def over : ℝ := ν (V ⊔ U) - ν V

theorem over_inf : over U V = ν U - ν (U ⊓ V) := by
  rw [over, sup_comm]
  linarith only [(len A).modular U V]

theorem over_swap : over U V = over V U + ν U - ν V := by
  rw [over, over, sup_comm]
  ring

theorem over_mono : Monotone (fun S => over S V) :=
  fun _ _ h => sub_le_sub ((len A).sb_mono (sup_le_sup_left h V)) le_rfl

theorem over_anti : Antitone (over U) := by
  intro S T h
  rw [over_inf, over_inf]
  exact sub_le_sub_left ((len A).sb_mono (inf_le_inf_left _ h)) _

theorem over_tri : over U W ≤ over U V + over V W := calc
  _ ≤ over (V ⊔ U) W := over_mono _ le_sup_right
  _ = over U (W ⊔ V) + over V W := by
    rw [over, over, over, sup_assoc]
    ring
  _ ≤ _ := add_le_add (over_anti U le_sup_right) le_rfl

theorem over_sup : over (U ⊔ V) W ≤ over U W + over V W := by
  have t := over_anti V (show W ≤ W ⊔ U from le_sup_left)
  unfold over at *
  rw [sup_assoc] at t
  linarith only [t]

theorem over_inter : over (U ⊓ W) (V ⊓ W) ≤ over U V := by
  apply le_trans _ (over_mono V (show U ⊓ W ≤ U from inf_le_left))
  dsimp only
  rw [over_inf, over_inf, show (U ⊓ W) ⊓ (V ⊓ W) = (U ⊓ W) ⊓ V from by
    rw [inf_comm V, ← inf_assoc, inf_assoc U W W, inf_idem]]

theorem over_push (f : Mor X Y) :
    over (f.push U) (f.push V) ≤ over U V := by
  rw [over, ← Mor.push_sup, over]
  linarith only [(len A).sb_push_add f (V ⊔ U), (len A).sb_push_add f V,
    (len A).sb_mono (show V ⊓ f.ker ≤ (V ⊔ U) ⊓ f.ker from inf_le_inf le_sup_left le_rfl)]

theorem defect_add (x y : Mor X X) :
    defect U (x+y) ≤ defect U x + defect U y := by
  refine le_trans (over_mono U ?_) (over_sup (x.push U) (y.push U) U)
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨_,⟨a,ha,rfl⟩,_,⟨a,ha,rfl⟩,(Mor.add_apply x y a).symm⟩

theorem defect_seq (x y : Mor X X) :
    defect U (x ≫ₐ y) ≤ defect U x + defect U y := by
  rw [defect,Mor.seq_push]
  exact (over_tri _ (y.push U) U).trans (add_le_add (over_push ..) le_rfl)

theorem defect_push (f : Mor X Y) (x : Mor X X) (y : Mor Y Y)
    (h : f ≫ₐ y = x ≫ₐ f) :
    defect (f.push U) y ≤ defect U x := by
  rw [defect, ← Mor.seq_push, h, Mor.seq_push]
  exact over_push ..

theorem defect_inter (x : Mor X X) (h : x.push V ≤ V) :
    defect (U ⊓ V) x ≤ defect U x :=
  le_trans (over_mono _ (le_inf (x.push_mono inf_le_left)
    ((x.push_mono inf_le_right).trans h))) (over_inter ..)

variable {J : Twin X} {r : ℝ}

theorem Full.mono (h : Full J r) {s} (hs : r ≤ s) : Full J s :=
  fun i => ⟨(h i).1.trans hs,(h i).2.trans hs⟩

/-- For a near-graph, length of an image is rank of its projection
operator up to errors from full and defect. -/
theorem Full.bounds (h : Full J r) (x : Bool → Mor X X) (s : Bool) :
    let f := bipro.map x
    (len A).rk (x s) - r ≤ ν (f.push J) ∧
      ν (f.push J) ≤ (len A).rk (x s) + r + defect J f := by
  intro f
  let p := bipro.proj (fun _ => X) s
  let V := f.push J
  obtain ⟨a,b⟩ := h s
  have e : p.push V = (x s).push (project J s) := by
    simp [V,p,f,project, ← Mor.seq_push]
  constructor
  · have l := (len A).sb_push_le p V
    rw [e] at l
    change _ ≤ ν V
    linarith only [l,b,(len A).sb_push_add (x s) (project J s),
      (len A).ker_add_rk (x s),
      (len A).sb_mono (inf_le_right (a := project J s) (b := (x s).ker))]
  · have l : ν (p.push V) ≤ (len A).rk (x s) :=
      (len A).sb_mono (by rw [e]; exact Mor.push_le_range ..)
    have k := over_inter V J p.ker
    rw [over] at k
    have u := (len A).sb_mono (le_sup_right (a := J ⊓ p.ker) (b := V ⊓ p.ker))
    change ν V ≤ _ + over V J
    change ν J - ν (p.push J) ≤ r at a
    linarith only [l,k,u,a,(len A).sb_push_add p V,(len A).sb_push_add p J]

theorem Full.reverse (h : Full J r)
    (x y : Bool → Mor X X)
    (hx : ∀ i, x i ≫ₐ y i ≫ₐ x i = x i) (hy : ∀ i, (y i ≫ₐ x i) ≫ₐ y i = y i) :
    defect J (bipro.map y) ≤
      2 * r + defect J (bipro.map x) +
        defect J (bipro.map (fun i => y i ≫ₐ x i)) +
        defect J (bipro.map (fun i => x i ≫ₐ y i)) := by
  let p i := x i ≫ₐ y i
  let q i := y i ≫ₐ x i
  let u := bipro.map x
  let v := bipro.map y
  let d := bipro.map q
  let U := u.push J
  let V := d.push J
  have xv : d.push U = U := by
    unfold U u d q
    rw [← Mor.seq_push]
    simp only [bipro.map_seq_map, hx]
  have yv : v.push V = v.push J := by
    unfold V v d q
    rw [← Mor.seq_push]
    simp only [bipro.map_seq_map, hy]
  have yu : v.push U = (bipro.map p).push J := by
    unfold U v u p
    rw [← Mor.seq_push]
    rw [bipro.map_seq_map]
  have k : over U V ≤ defect J u := calc
    _ = over (d.push U) V := by rw [xv]
    _ ≤ _ := over_push U J d
  have a : over V U ≤ 2*r + defect J u + defect J d := by
    have m : (len A).rk (q false) ≤ (len A).rk (x false) :=
      (len A).rk_seq_le_right ..
    rw [over_swap]
    have b : ν V ≤ (len A).rk (q false) + r + defect J d := (h.bounds q false).2
    have c : (len A).rk (x false) - r ≤ ν U := (h.bounds x false).1
    linarith only [m,b,c,k]
  change over (v.push J) J ≤ _
  rw [← yv]
  refine (over_tri _ (v.push U) _).trans (add_le_add ((over_push V U v).trans a) ?_)
  rw [yu]
  exact le_rfl

end OAI.NumberTheory.Langlands.Law.Swap
