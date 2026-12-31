module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-! # Seed relations seen on the live scans -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG _root_.CategoryTheory Filter

-- Keep projection defeq costs down
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {M : Machine I}

namespace Shoot

variable {a b c : Grain M.N}

theorem Same.mx {f g : Shoot M a b} {U} (h : f.Same U g) :
    f.mx.Same U g.mx :=
  h.mono fun _ k _ => funext fun _ => funext fun _ => k

theorem mx_zero : (0 : Shoot M a b).mx = 0 := rfl

theorem mx_add (f g : Shoot M a b) : (f+g).mx = f.mx + g.mx := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem mx_id : (id M a).mx = .id M a.box := by
  funext i j k l
  cases k; cases l
  simp [mx, MX.id, Mat.id, Mat.rows, onlyAt]
  rfl

theorem mx_seq (f : Shoot M a b) (g : Shoot M b c) :
    (f.seq g).mx = f.mx.seq g.mx := by
  funext i j k l
  unfold MX.seq Mat.seq
  let : Unique (b.box i).idx := inferInstanceAs (Unique Unit)
  rw [Fintype.sum_unique]
  rfl

end Shoot


namespace Grove

variable (G : Grove M)
  {D : Type} [AddCommGroup D] {eff : D → Prop}
  {C : Type} [Category.{0} C] [Preadditive C]
  (X : (G.seeds eff).Rep C)

abbrev branch (x y : G.V × D) :=
  Shoot M (G.grain x.1) (G.grain y.1)

/-- A correspondence between shoots and arrows of a representation,
closed under composition. -/
structure Tender where
  bears {x y} : (X.obj x ⟶ X.obj y) → G.branch x y → Prop
  stroke {x y} (e : (G.seeds eff).edge x y) :
    bears (X.map e) (G.shoot eff e)
  zero {x y} : bears (x:=x) (y:=y) 0 0
  add {x y} {u v : X.obj x ⟶ X.obj y} {f g} :
    bears u f → bears v g → bears (u+v) (f+g)
  id {x} : bears (𝟙 (X.obj x)) (.id M _)
  seq {x y z} {u : X.obj x ⟶ X.obj y} {v : X.obj y ⟶ X.obj z} {f g} :
    bears u f → bears v g → bears (u ≫ v) (f.seq g)
  eq {x y} {u v : X.obj x ⟶ X.obj y} {f g} :
    bears u f → bears v g → f.Same G.hedge.st.U g → u = v

namespace Tender
variable {G X} (t : G.Tender X)

theorem sums {x y} {κ : Type} {u : κ → (X.obj x ⟶ X.obj y)}
    {f : κ → G.branch x y} (h : ∀ k, t.bears (u k) (f k)) (s : Finset κ) :
    t.bears (∑ k ∈ s, u k) (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using t.zero
  | @insert k s hk ih =>
    simpa only [Finset.sum_insert hk] using t.add (h k) ih

include t

theorem horiz {i j} (d : D) (x : G.edge i j) :
    t.bears (x:=(i,d)) (y:=(j,d)) ((X.row d).map x) x.shoot := by
  have w := t.stroke (x:=(i,d)) (y:=(j,d)) (@Graph.BoxEdge.horizontal G.graph (relief eff) i j x d)
  exact w

theorem plants (d : D) : G.Plants (X.row d) where
  same {i j} x y := by
    have w := t.eq (t.horiz (i:=i) (j:=j) d x) (t.horiz d y)
    exact w
  id {i} x h := by
    have w := t.eq (t.horiz (i:=i) (j:=i) d x) t.id
    exact w (by rw [h])
  seq {i j k} x y z h := by
    have w := t.eq (t.horiz (i:=i) (j:=k) d z)
      (t.seq (t.horiz (i:=i) (j:=j) d x) (t.horiz d y))
    exact w (by rw [h])
  sums {i j} _ _ x y := by
    have w := t.eq (t.horiz (i:=i) (j:=j) d y)
      (t.sums (fun k => t.horiz d (x k)) Finset.univ)
    exact w

end Tender
end Grove


namespace Playbill
variable {ι D : Type} [AddCommGroup D] (B : Playbill M D ι)
  {x y z : B.seeds.Obj}

def carry (p : B.edict.Packet) (f : B.grove.branch x y) :=
  (f.mx.wl B.stamp.batch).wr p.val.box

theorem carry_same {U} (p : B.edict.Packet) {f g : B.grove.branch x y}
    (h : f.Same U g) : (B.carry p f).Same U (B.carry p g) :=
  (h.mx.wl _).wr _

theorem carry_zero (p : B.edict.Packet) :
    B.carry (x:=x) (y:=y) p 0 = 0 := by
  unfold carry
  rw [Shoot.mx_zero, MX.wl_zero, MX.wr_zero]

theorem carry_add (p : B.edict.Packet) (f g : B.grove.branch x y) :
    B.carry p (f+g) = B.carry p f + B.carry p g := by
  unfold carry
  rw [Shoot.mx_add, MX.wl_add, MX.wr_add]

theorem carry_id (p : B.edict.Packet) :
    B.carry (x:=x) (y:=x) p (.id M _) = .id M _ := by
  unfold carry
  rw [Shoot.mx_id, MX.wl_id, MX.wr_id]

theorem carry_seq (p : B.edict.Packet) (f : B.grove.branch x y)
    (g : B.grove.branch y z) :
    B.carry p (f.seq g) = (B.carry p f).seq (B.carry p g) := by
  unfold carry
  rw [Shoot.mx_seq, MX.wl_seq, MX.wr_seq]


def grip (x y) (f : B.grove.branch x y) (p : B.edict.Packet) :
    MX M (B.plate x p.val).box (B.plate y p.val).box :=
  B.carry p f

theorem grip_zero (p : B.edict.Packet) : B.grip x y 0 p = 0 :=
  B.carry_zero (x:=x) (y:=y) p

theorem grip_add (p : B.edict.Packet) (f g : B.grove.branch x y) :
    B.grip x y (f+g) p = B.grip x y f p + B.grip x y g p :=
  B.carry_add p f g

theorem grip_id (p : B.edict.Packet) :
    B.grip x x (.id M _) p = .id M _ :=
  B.carry_id (x:=x) p

theorem grip_seq (p : B.edict.Packet) (f : B.grove.branch x y)
    (g : B.grove.branch y z) :
    B.grip x z (f.seq g) p = (B.grip x y f p).seq (B.grip y z g p) :=
  B.carry_seq p f g

variable {B} {b : ℕ} [CastLaw]

theorem Stocked.tender (s : B.Stocked b)
    {C : Type} [Category.{0} C] [Preadditive C]
    {X : B.seeds.Rep C} {sc : Scan X B.roll} (h : sc.Detects B.test.high) :
    Nonempty (B.grove.Tender X) := by
  obtain ⟨a,v,r⟩ := s.verified.via
  exact ⟨{
    bears := fun {i j} u f => ∀ᶠ p : B.test.Packet in B.test.high,
      a.pass false _ _ (B.grip i j f p) ∧
      sc.sees p u (B.reader.map _ _ (B.grip i j f p))

    stroke {i j} e := by
      filter_upwards [h.live i,h.live j] with p hi hj
      exact ⟨s.cast.pass v.toAdmits e p hi hj,h.stroke _ hi hj⟩
    zero {i j} := by
      filter_upwards [h.live i,h.live j] with p hi hj
      obtain ⟨k,z⟩ := r.zero _ _ (s.lit hi) (s.lit hj)
      rw [B.grip_zero,z]
      exact ⟨k,h.zero hi hj⟩
    add {i j _ _ _ _} hu hv := by
      filter_upwards [h.live i,h.live j,hu,hv] with p hi hj f g
      obtain ⟨k,z⟩ := r.add (s.lit hi) (s.lit hj) f.1 g.1
      rw [B.grip_add,z]
      exact ⟨k,h.add f.2 g.2⟩
    id {i} := by
      filter_upwards [h.live i] with p hi
      obtain ⟨k,z⟩ := r.id _ (s.lit hi)
      rw [B.grip_id,z]
      exact ⟨k,h.refl hi⟩
    seq {i j k _ _ _ _} hu hv := by
      filter_upwards [h.live i,h.live j,h.live k,hu,hv] with p hi hj hk f g
      obtain ⟨k,z⟩ := r.seq (s.lit hi) (s.lit hj) (s.lit hk) f.1 g.1
      rw [B.grip_seq,z]
      exact ⟨k,h.seq f.2 g.2⟩
    eq {i j _ _ _ _} hu hv l := h.eq <| by
      rw [s.station] at l
      filter_upwards [h.live i,h.live j,hu,hv] with p hi hj f g
      exact ⟨_,f.2,(r.same (s.lit hi) (s.lit hj) f.1 (B.carry_same p l)).2.symm ▸ g.2⟩ }⟩

namespace Production

variable [CanvasLaw] {L : Lab ι} (p : B.Production L b) (m : Seal.Mode)

def tender (p : B.Production L b) (m : Seal.Mode) :
    B.grove.Tender ((B.scene L).gen m) :=
  Classical.choice <| by
    obtain ⟨_,d⟩ := p.valid.scan m
    exact p.toStocked.tender d

include p

theorem plants (d : D) :
    B.grove.Plants (((B.scene L).gen m).row d) :=
  (p.tender m).plants d

theorem same (e f : B.seeds.edge x y)
    (h : (B.grove.shoot _ e).Same B.grove.hedge.st.U (B.grove.shoot _ f)) :
    ((B.scene L).gen m).map e = ((B.scene L).gen m).map f :=
  let t := p.tender m
  t.eq (t.stroke e) (t.stroke f) h

theorem map_eq (e f : B.seeds.edge x y)
    (h : ∀ t, B.roll.live x t → B.roll.live y t →
      B.roll.stroke e t = B.roll.stroke f t) :
    ((B.scene L).gen m).map e = ((B.scene L).gen m).map f := by
  obtain ⟨_,d⟩ := p.valid.scan m
  exact d.eq <| (d.live x).mp <| (d.live y).mono fun t j i =>
    ⟨_,d.stroke e i j, (h t i j).symm ▸ d.stroke f i j⟩

theorem map_iso (e : B.seeds.edge x y)
    (h : ∀ t, B.roll.live x t → B.roll.live y t → IsIso (B.roll.stroke e t)) :
    IsIso (((B.scene L).gen m).map e) := by
  obtain ⟨_,d⟩ := p.valid.scan m
  exact d.iso (((d.live x).and (d.live y)).mono fun t v =>
    ⟨_,d.stroke e v.1 v.2,h t v.1 v.2⟩)

theorem map_square {w} (a : B.seeds.edge x y) (b : B.seeds.edge y z)
    (c : B.seeds.edge x w) (d : B.seeds.edge w z)
    (h : ((B.grove.shoot _ a).seq (B.grove.shoot _ b)).Same B.grove.hedge.st.U
      ((B.grove.shoot _ c).seq (B.grove.shoot _ d))) :
    ((B.scene L).gen m).map a ≫ ((B.scene L).gen m).map b =
      ((B.scene L).gen m).map c ≫ ((B.scene L).gen m).map d :=
  let t := p.tender m
  t.eq (t.seq (t.stroke a) (t.stroke b)) (t.seq (t.stroke c) (t.stroke d)) h

theorem quiet : ((B.scene L).gen m).Quiet := by
  intro i j a b e f
  apply p.map_square m
  change ((Shoot.id M _).seq e.shoot).Same _ (e.shoot.seq (.id M _))
  rw [Shoot.id_seq,Shoot.seq_id]

end Production
end Playbill

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
