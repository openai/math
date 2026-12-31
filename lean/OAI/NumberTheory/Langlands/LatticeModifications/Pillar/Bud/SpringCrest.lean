module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Bud.SpringHill
import OAI.NumberTheory.Langlands.LatticeModifications.SparkGap

/-!
# Top Koszul generation

The top layer gap bounds the defect of generation (even for arbitrary
raw arrows on a cube). Apply at coupon layers to obtain generation up
to one lower shift.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open PIT Filter Supply
open scoped Ac

namespace Bud
open Holders
open scoped Topology

variable {I σ H : Type} [AddCommGroup H] {M : Machine I}
variable {s : Station I} {p : Lamps M} {O : Orchard σ} {q : Annual s p O H}
variable {h : Holders p} {F : O.Fee → h.Panel}
variable {w x y : Qty} {a b c : O.Fee} {t : ℝ}

open Annual Cube
variable {n : ℕ}

section
variable {C : Ac} [Abel C] [Measured C] {X : Vtx (n+1) → C}
variable {e : ∀ v t, Edge v t → Mor (X v) (X t)}
variable {S T : ∀ v, Sb (X v)}

theorem top_price (k : Layer (n+1) (n+1)) (U : Sb (X k))
    (l : T k ≤ U) (g : ∀ v (d : Edge v k.val), (e v k d).push (S v) ≤ U) :
    gap (S k) U ≤ len C (Cube.gap _ e S T (n+1)) := by
  have z : layerCut X T (n+1+1) = ⊤ := by
    refine top_unique (Sb.le_prodPi_iff.mpr ?_)
    rintro ⟨v,hv⟩; have := level_add_codim v; omega
  have d : demand _ e S T (n+1) = layerCut X S (n+1) := by simp [demand,z]
  let p := bipro.proj (fun v : Layer _ _ => X v) k
  have r : p.push (supply _ e S T (n+1)) ≤ U := by
    rw [supply,Mor.push_sup]
    apply sup_le
    · simp only [p,layerCut,Sb.push_proj_prodPi]; exact l
    rw [← Mor.seq_push,Mor.push_le_iff,layerCut,Sb.prodPi_le_iff]
    intro v
    rw [← Mor.seq_pull,← Mor.push_le_iff]
    change (bipro.entry _ k v).push _ ≤ _
    rw [entry_diff]
    by_cases h : Edge v.val k.val
    · rcases Fire.variants h with i|i <;>
        simpa [inc_edge h,i] using g v h
    · simp [inc_zero h]
  have id (Y : C) (A B : Sb Y) : len C (A.defect B) = gap A B := by
    rw [Sb.gap_eq_rk,Length.rk_incl_seq]
    rfl
  have y : p.push (layerCut X S (n+1)) = S k := Sb.push_proj_prodPi ..
  rw [Cube.gap,d,id,← y,Mor.gap_gc]
  exact gap_anti_right (Mor.push_le_iff.mp r) _

end

variable {Y : Fin (n+1) → I → Tokens} {E : Battery M}
variable {f : ∀ j, StepOp (Y j) E} {g : ∀ j, Button M (Y j)}
variable {A : I → Tokens} {m : I → Marker}

def finish (A : I → Tokens) (Y : Fin (n+1) → I → Tokens) (i) := A i ∪ full Y i
def penult (A : I → Tokens) (Y : Fin (n+1) → I → Tokens) (j) (i) :=
  A i ∪ partialAt Y j i

def recovers (q : Annual s p O H) (A : I → Tokens) (m) (f : ∀ j, StepOp (Y j) E) (a b : O.Fee) :=
  q.Incl m (V := fun i => q.wire (finish A Y) i ⊗ₒ E i)
    (fun i => (q.plate 0 b).wr i (finish A Y i) (E i))
    (fun i => (q.lo 0 b).wr i (finish A Y i) (E i) ⊔
      Finset.univ.sup fun j => (f j).push (q.plate 0 a) i (penult A Y j i) (finish A Y i))

theorem included {V : Battery M} {S T : ∀ i, (p i).Cut (V i)}
    {D : ∀ i, (p i).C} (t : q.RawSmall m D)
    (r : ∀ i, gap (S i) (T i) ≤ len _ (D i)) : q.Incl m S T := by
  have e (i) : @drop (q.shop i) _ (S i) (T i) = gap (S i) (T i) :=
    (gap_eq (S i) (T i)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · filter_upwards [(q.cash m).pos] with i hi
    rw [e]; exact div_nonneg (gap_nonneg ..) hi.le
  · filter_upwards [(q.cash m).pos] with i hi
    rw [e]; exact div_le_div_of_nonneg_right (r i) hi.le

theorem recovery {P Q : Vtx (n+1) → Plate p}
    (hi : P (crest _) = q.plate 0 b)
    (lo : Q (crest _) = q.lo 0 b)
    (pr : ∀ v, level v = n → P v = q.plate 0 a)
    (t : q.RawSmall m (fun i =>
      tooth f P Q i (fun v => peakWord A Y v i) (n+1))) :
    recovers q A m f a b := by
  unfold recovers
  rw [show finish A Y = peakWord A Y (crest _) from crest_word.symm,← hi,← lo]
  apply included t
  intro i
  refine top_price (e := spoke p f i _) (S := fun v => (P v).wr i (peakWord A Y v i) (E i))
    (T := fun v => (Q v).wr i (peakWord A Y v i) (E i)) ⟨crest _,crest_level⟩ _ le_sup_left (by
    intro v d
    let j := d.step.choose
    apply le_trans _ le_sup_right
    apply le_trans _ (Finset.le_sup (Finset.mem_univ j))
    change (f j).push (P v) i (peakWord A Y v i) _ ≤ _
    have l : level v = n := Nat.succ.inj (d.level.symm.trans crest_level)
    rw [crest_src d.step.choose_spec,pr v l]
    exact le_refl _)

theorem Sun.recovers_block (u : Sun q h F) (cubic : q.Cubic O.native)
    (dim : O.dim < n+1)
    (hw : s.F.White w) (a : O.Fee) (ha : O.Live (q.ink w) a)
    (hY : Block s w Y)
    (vch : ∀ j, q.Voucher (g j) O.native 0 (q.ink w) a)
    (plays : Plays s f g)
    (z : q.Post 0 A m) (fit : Fits s A m (full Y)) :
    recovers q A m f (n • a) ((n+1) • a) := by
  let T := O.native.full ⊤ ⊤ (n+1) q.W (q.z 0 A) 0 ⟨q.ink w,a⟩
  have t : T.Pairable := by
    obtain ⟨_,r⟩ := z.mark
    exact u.mix.pairable_top u.ready.sound u.ready.sound u.ready.window dim
      (u.warm.whole.white r.toMark) ha
  have eq (v) : T.a v = level v • a := zero_add _
  have e : T.a (crest _) = (n+1) • a := by rw [eq,crest_level]
  refine recovery ?_ ?_ ?_ (cubic T t (fun _ => 0) (peakWord A Y) m ?_ f g plays ?_ _
    (Nat.zero_le _))
  · rw [high,e]
  · rw [low,e]; rfl
  · intro v hv; rw [high,eq,hv]
  · intro v _
    have p := u.peaks fit hY hw z v
    exact ⟨p.1,p.2.symm⟩
  · intro j
    exact ⟨_,_,rfl,vch j,fun _ _ d _ => ⟨(add_zero 0).symm,peak_later fit hY d⟩⟩

def sheaf (P : h.Panel) (A : I → Tokens) (f : ∀ j, StepOp (Y j) E) :
    h.Cuts (fun i => M.V i (finish A Y i) ⊗ₒ E i) :=
  fun i => Finset.univ.sup fun j =>
    (h i).c.map ((f j).act i (penult A Y j i) (finish A Y i))
      (P.wr i (penult A Y j i) (E i))

theorem Sun.shows_sheaf (u : Sun q h F) (ha : O.Valid a) :
    h.Shows s.U (sheaf (F a) A f)
      (fun i => Finset.univ.sup fun j =>
        (f j).push (q.plate 0 a) i (penult A Y j i) (finish A Y i)) := by
  refine shows_sup u.warm.holder _ fun j => ?_
  exact ((u.warm.frame _ ha).wr (penult A Y j) E).map
    (payment (f j) _ (finish A Y))

set_option backward.isDefEq.respectTransparency.types false in
def stacked (s : Station I) (P Q : h.Panel) (A : I → Tokens) (m)
    (f : ∀ j, StepOp (Y j) E) :=
  let c := h.wr (Q.on (finish A Y)) E
  (h.cash s m).Light c (fun i => h.push 1 c i ⊔ sheaf P A f i)

set_option backward.isDefEq.respectTransparency.types false in
theorem Sun.stacks (u : Sun q h F) (ha : O.Valid a) (hb : O.Valid b)
    (r : RankOne M s.U E)
    (z : q.Post 0 (finish A Y) m)
    (k : recovers q A m f a b) : stacked s (F a) (F b) A m f := by
  have high := (u.warm.frame _ hb).wr (finish A Y) E
  have low := (u.warm.frame _ (hb.shift u.ready.sound u.ready.window.le)).wr (finish A Y) E
  dsimp only [stacked]; rw [push_wr]
  exact ((high.incl (low.sup (u.shows_sheaf ha)) u.ready.rate).mp k).trans
    ((light_wr u.warm.holder r (u.warm.upper z hb)).sup (.refl _))

theorem finish_post (u : Sun q h F) (fit : Fits s A m (full Y)) (hY : Block s w Y)
    (hw : s.F.White w) (z : q.Post 0 A m) :
    q.Post 0 (finish A Y) m :=
  (u.climbs (U := .univ) fit hY hw z).1

end Bud
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
