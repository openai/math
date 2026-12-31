module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig.RigBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Digits

/-!
# Sheet laws on a rig
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig

open scoped Ac
open Filter Thick
open Request

variable {K P : GField} {r : Request K P}

private theorem push_all {C : Ac} [Abel C] {X Y : C} (f : Mor X Y)
    {ι : Type} (T : Finset ι) (U : ι → Sb X) :
    f.push (T.sup U) = T.sup fun i => f.push (U i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, Mor.push_sup, ih]

namespace Wave

variable {I : Type} {F : Filter I}
    {D : I → ℝ} {R : I → AR (weights P)} {S : ∀ i, (R i).Stationary}
    {B : ∀ i, Rig r (D i) (S i)} (h : Wave F B)
variable (v : r.V) {ι : Type} [Fintype ι]
include h

lemma cover (ord : v ∈ r.world.ordinary) (s : ℝ) {w : ℝ} {J : Band K.G}
    (hJ : r.world.Short J) (H : ι → Band K.G) (he : Finset.univ.sup H = J) (l t) :
    ∀ᶠ i in F, (Finset.univ.sup fun j =>
      ((((B i).placeDiag v).send s w (H j) s w J).seg l t).range) = ⊤ := by
  have le (j) : H j ≤ J := (Finset.le_sup (Finset.mem_univ j)).trans_eq he
  have eq := eventually_all.mpr fun j => h.send_range v s (le_refl w) (le j) l t
  subst J
  filter_upwards [eq, (h.sweep v s).cover ord H hJ w l t] with i e hu
  have mono : ((B i).incl v s w (Finset.univ.sup H) l t).Monic :=
    (R i).shutterMono ..
  apply mono.push_injective
  rw [push_all, Mor.push_top]
  simp_rw [e]
  rw [← hu]
  exact ((R i).shutterRange ..).symm

variable {x y : r.A → ℝ} {s l t : ℝ}

private lemma away (hx : 0 ≤ width x) (hs : s = r.world.hub v x) (l t) :
    ∀ᶠ i in F, Sweep.Away ((B i).disk v s) l t (width x)
      ((B i).project v s x l t) (r.node (D i) x - r.spur (D i) v s) := by
  filter_upwards [h.spur v s, h.node x] with i g j
  have p := spur_le_node hx hs.ge j.1
  have ew : wide (D i) (r.node (D i) x) = width x :=
    (wide_node ..).trans (max_eq_left hx)
  constructor
  · exact sub_nonneg.mpr p
  · change width x + _ = wide (D i) (r.spur (D i) v s)
    rw [wide, eq_sub_iff_add_eq, add_assoc, ← Digits.total_add, sub_add_cancel]
    exact eq_sub_iff_add_eq.mp ew.symm
  · exact sub_eq_zero.mpr (node_spur hx hs)
  · exact (h.law i).at_ker v l t g j p
  · change len _ ((R i).win v.val ((B i).row (r.node (D i) x)) l t) = _
    rw [(R i).len_win, (h.law i).rank j, ew]

local notation "Ph" => r.phase v.val
variable {w : ι → ℝ} {J : ι → Band K.G}

private lemma joint
    (ha : Pairwise fun i j => (Ph).Apart ((J i).profile (w i)) ((J j).profile (w j)))
    (s x l t) :
    ∀ᶠ i in F, ((B i).placeDiag v).joint s w J x l t =
      ((B i).project v s x l t).push
        (((B i).disk v s).rect (∑ j, (J j).profile (w j)) l t) := by
  filter_upwards [(h.sweep v s).sum (f := fun j => (J j).profile (w j)) ha
    Finset.univ l t] with i e
  rw [e, push_all]
  exact Finset.sup_congr rfl fun _ _ => emit_range ..

lemma sheet (hx : 0 ≤ width x) (hs : s = r.world.hub v x) (hw : 0 ≤ w)
    (ha : Pairwise fun i j => (Ph).Apart ((J i).profile (w i)) ((J j).profile (w j)))
    (hu : (Ph).Uniform (∑ i, (J i).profile (w i))) (hlt : l ≤ t) :
    ∀ᶠ i in F, rk (((B i).placeDiag v).joint s w J x l t) =
      K.d * (t-l) * min (width x) (∑ i, mass (w i) (J i)) := by
  filter_upwards [h.joint v ha s x l t, h.away v hx hs l t,
    (h.sweep v s).project hx hu l t hlt] with i e g hp
  rw [e, hp g, Sweep.cost_sum hu hw]

omit h in
private lemma imp {p : Prop} {q : I → Prop} (hp : p → ∀ᶠ i in F, q i) :
    ∀ᶠ i in F, p → q i := by
  by_cases h : p
  · exact (hp h).mono fun _ hi _ => hi
  · exact Eventually.of_forall fun _ hi => (h hi).elim

lemma reset {a} (ha : r.world.addr v = some a)
    (hyx : y ≤ x) (hxy : ∀ i, i ≠ a → x i = y i)
    (hy : 0 ≤ width y) (hs : s = r.world.hub v x)
    (apart : Pairwise fun i j => (Ph).Apart ((J i).profile (w i)) ((J j).profile (w j)))
    {b : ℝ} (hb : 0 ≤ b) (hf : (Ph).Full b (∑ i, (J i).profile (w i)))
    {c} (hc : ∀ i, c ≤ (J i).left) (hlt : l ≤ t) :
    ∀ᶠ i in F,
      let u := x a - y a
      let m := b * ((Ph).L / (Ph).e)
      let k := ((((B i).placeDiag v).shrink x y).seg l t).ker
      let j := ((B i).placeDiag v).joint s w J x l t
      (t - l ≤ (m - u) * Real.exp c → k ≤ j) ∧
        (t - l ≤ (u - m) * Real.exp c → j ≤ k) := by
  have hx := up hyx hy
  have hu : 0 ≤ x a - y a := sub_nonneg.mpr (hyx a)
  filter_upwards [h.spur v s, h.node x, h.node y, h.joint v apart s x l t,
    imp ((h.sweep v s).covers hb hf (Sweep.above_sum hc) rfl hu hlt),
    imp ((h.sweep v s).covered hb hf (Sweep.above_sum hc) rfl hlt (u := x a - y a))]
    with i g j k e lo hi
  have own : ((((B i).placeDiag v).shrink x y).seg l t).ker =
      ((B i).project v s x l t).push (Sweep.digitRect ((B i).disk v s) (x a - y a) l t) :=
    (h.law i).own v l t g j k (spur_le_node hx hs.ge j.1) (node_anti hyx hy)
      (node_spur hx hs) hu (node_sub ha hx hy hxy)
  rw [e, own]
  exact ⟨fun h => Mor.push_mono _ (lo h), fun h => Mor.push_mono _ (hi h)⟩

end Wave
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig
