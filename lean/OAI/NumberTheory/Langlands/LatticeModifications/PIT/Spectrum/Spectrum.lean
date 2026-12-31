module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Verify
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SpectrumMix
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# Spectrum: aggregate verification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spectrum

open Filter Cube
open scoped Ac Topology

variable {I K D ι : Type} {M : Machine I} (b : Spectrum M D)
  (s : Station I) {pick : K → M.Pick}

abbrev seam (a : Batch M.N) (i) :
    (bpFuse (M.Mask i) (b.lamp i).C).Seam (fun _ => glow b.lamp a i) (b.obj a i) :=
  Fuse.link ..

theorem cut_cell (a : Sheet M.N D) (k i) :
    (b.seam a.box i).Cut (b.cell a k i) (b.room a k i) :=
  bpFuse.cut _

theorem depth_arrow (a : Batch M.N) (i) :
    (b.seam a i).Arrow (b.seam a i)
      (fun _ => (b.ink i).depth _) ((b.ink i).depth _) :=
  bpFuse.scalar _ _

theorem arrow_glow {a d} (f : MX M a d) (i) :
    (b.seam a i).Arrow (b.seam d i) (f.glow b.lamp i) (b.map f i) :=
  bpFuse.arrow _

variable [Serre.Available.{0}]

abbrev airObj (a : Batch M.N) := (air s b.lamp).fuse.obj (b.obj a)
abbrev airMap {a d} (f : MX M a d) : Mor (b.airObj s a) (b.airObj s d) :=
  (air s b.lamp).fuse.map (b.map f)
abbrev airRoom (a : Sheet M.N D) (k : Bool) : Sb (b.airObj s a.box) :=
  (air s b.lamp).fuse.cut (b.room a k)

@[instance_reducible]
def screen : Screen M D s.U (air s b.lamp).world where
  obj := b.airObj s
  map := b.airMap s
  cut := b.airRoom s
  zero := by
    intro a d
    have e (i) : b.map (0 : MX M a d) i = 0 := by
      rw [map, funext (MX.glow_zero _ _ _ i), bipro.map_zero]
    rw [airMap, funext e, Fuse.map_zero]
  id := by
    intro a
    have e (i) : b.map (MX.id M a) i = aid _ := by
      rw [map, funext (MX.glow_id _ _ i), bipro.map_aid]
    rw [airMap, funext e, Fuse.map_aid]
  add f g := by
    have e (i) : b.map (f + g) i = b.map f i + b.map g i := by
      rw [map, funext (MX.glow_add _ _ _ i), bipro.map_add]
      rfl
    unfold airMap
    rw [funext e, Fuse.map_add]
  seq f g := by
    have e (i) : b.map (f.seq g) i = b.map f i ≫ₐ b.map g i := by
      unfold map
      rw [funext (MX.glow_seq _ _ _ i), bipro.map_seq_map]
    unfold airMap
    rw [funext e, Fuse.map_seq]
  same h :=
    (air s b.lamp).map_congr <| h.mono fun i hi => by
      unfold map
      exact congrArg _ (funext fun j => by simp only [MX.glow, MX.fire, hi])

variable {b s}

theorem Summable.clear (h : b.Summable pick s.U) {n} {X : Board M D n} {k}
    (g : ∀ t, (b.pick (pick t)).gapFee s X k) :
    (b.screen s).clear X k := by
  have e := (haze s.U b.ink).gap_test
    (fun i v => b.obj (X.obj v).box i)
    (fun i _ _ a => b.map (X.map a.le) i)
    (fun i v => b.room (X.obj v) false i)
    (fun i v => b.room (X.obj v) true i)
    k
  rw [haze.cost_eq] at e
  refine e.mpr (h.vanish
    (fun i j => gap (fun v => glow b.lamp (X.obj v).box i)
      (fun _ _ a => (X.map a.le).glow b.lamp i j)
      (fun v => b.cell (X.obj v) false i j)
      (fun v => b.cell (X.obj v) true i j)
      k)
    _ ?_ g)
  exact fun i => Fuse.Seam.gap_iso
    (fun v => b.seam (X.obj v).box i)
    (fun _ _ _ => b.arrow_glow ..) (fun _ => b.cut_cell ..) (fun _ => b.cut_cell ..) k

variable {a d : Sheet M.N D}

structure Rules (b : Spectrum M D) (pick : K → M.Pick) (s : Station I)
    (a : Sheet M.N D) : Prop extends b.Summable pick s.U where
  individual : ∀ t, (b.pick (pick t)).Rules s a

private abbrev bill (b : Spectrum M D) (a : Sheet M.N D) (i) (j) :=
  (b.cell a false i j).defect (b.cell a true i j)

omit [Serre.Available] in
private theorem bill_iso (b : Spectrum M D) (a : Sheet M.N D) (i) :
    Nonempty (IsoA (bipro (bill b a i))
      ((b.room a false i).defect (b.room a true i))) :=
  (b.cut_cell ..).defect_iso (b.cut_cell ..)

namespace Rules

variable (ha : b.Rules pick s a)
include ha

theorem good : (b.ports a).Good s.U := by
  apply Ports.good_of_cost
  · exact ha.vanish
      (fun i j => (b.cell a true i j).defect (b.cell a false i j))
      _ (fun i => (b.cut_cell ..).defect_iso (b.cut_cell ..))
      (fun t => (ha.individual t).mono)
  · exact ha.vanish
      (fun i j => (((b.ink i).depth _).push (b.cell a false i j)).defect (b.cell a true i j))
      _ (fun i => ((b.depth_arrow ..).push (b.cut_cell ..)).defect_iso (b.cut_cell ..))
      (fun t => (ha.individual t).deep)
  · exact ha.bound (bill b a) _ (bill_iso b a) (fun t => (ha.individual t).bounded)

theorem len_of_price {c m : ℝ}
    (k : ∀ t, Tendsto ((b.pick (pick t)).price a) s.U.f (𝓝 c))
    (v : Tendsto b.totalWeight s.U.f (𝓝 m)) :
    len _ ((b.reader s.U).obj a) = m*c :=
  tendsto_nhds_unique ha.good.tendsto (ha.tendsto (bill b a) _ (bill_iso b a) k v)

theorem len_reader {c m : ℝ}
    (k : ∀ t, len _ (((b.pick (pick t)).reader s.U).obj a) = c)
    (v : Tendsto b.totalWeight s.U.f (𝓝 m)) :
    len _ ((b.reader s.U).obj a) = m*c :=
  ha.len_of_price (fun t => by rw [← k t]; exact (ha.individual t).tendsto_price) v

variable (hd : b.Rules pick s d) {f : MX M a.box d.box}
include hd

theorem sends {z} (h : (b.lease pick s).pass z a d f) (c) :
    (b.airMap s f).push (b.airRoom s a c) ≤ b.airRoom s d (c||z) := by
  rw [airMap, airRoom, airRoom, ← Fuse.cut_push, ← subtle_iff_air]
  refine ha.thin
    (fun i j => ((f.glow b.lamp i j).push (b.cell a c i j)).defect (b.cell d (c||z) i j))
    _ (fun i => ((b.arrow_glow ..).push (b.cut_cell ..)).defect_iso (b.cut_cell ..)) ?_
  intro t
  exact h t c _ _ (ha.individual t).auth (hd.individual t).auth

theorem square (h : (b.lease pick s).pass false a d f) :
    ha.good.sq.Square hd.good.sq (b.airMap s f)
      ((light s.U b.ink).map ((b.reader s.U).map a d f)) :=
  ha.good.square hd.good _ (ha.sends hd h false) (ha.sends hd h true)

end Rules

namespace Laws

variable [AddCommGroup D] {e : Edict M D ι} (h : b.Laws pick e)
include h

omit [Serre.Available] in
theorem rules (x : Valuable e.st e.head a) : b.Rules pick e.st a where
  toSummable := h.toSummable
  individual t := (h.pickLaws t).rules x

omit [Serre.Available] in
theorem valid : (b.lease pick e.st).Valid e where
  growth a d f x y r s g t := (h.pickLaws t).valid.growth a d f x y r s g
  go := by
    intro x k a d f hx u v ok ok' l l' go t
    exact (h.pickLaws t).valid.go x hx u v ok ok' l l' go
  launch l x y hx u live v w e t :=
    (h.pickLaws t).valid.launch l x y hx u live v w e

theorem checks : (b.screen e.st).Checks e where
  primitive X x r g u v w k := h.clear fun t => (h.pickLaws t).primitive X x r g u v w k
  launch l x r u v w k := h.clear fun t => (h.pickLaws t).launch l x r u v w k

theorem stable :
    (b.lease pick e.st).StableOn e.st.U (Valuable e.st e.head) := by
  have k := fun t => (b.pick (pick t)).stable e.st (h.pickLaws t).rules
  exact {
    zero x y t := (k t).zero x y
    id x t := (k t).id x
    add x y f g t := (k t).add x y (f t) (g t)
    seq x y z f g t := (k t).seq x y z (f t) (g t)
    kill x y f t := (k t).kill x y (f t)
    same x y f g t := (k t).same x y (f t) g
  }

@[instance_reducible]
def monitor :
    Monitor (b.screen e.st) (b.reader e.st.U) (b.lease pick e.st) (Valuable e.st e.head) where
  stable := h.stable
  af := light ..
  exact := (light_sat ..).exact
  faithful := (light_sat ..).faithful
  sq x := (h.rules x).good.sq
  hi x := (h.rules x).good.sq_hi
  lo x := (h.rules x).good.sq_lo
  square x y := (h.rules x).square (h.rules y)
  kill x y f := (h.rules x).sends (h.rules y) f false

variable (pad : 0 ≤ e.st.pad) (v : e.head.Valid e.st.F)
include pad v

theorem reads : (b.lease pick e.st).Reads (b.reader e.st.U) e.st e.head :=
  h.monitor.reads (Lit.valuable pad v)

theorem verified : (b.reader e.st.U).Verified e :=
  h.monitor.verified (Lit.valuable pad v) h.valid h.checks

theorem late {w z} {l : Launch M D} (ok : ∃ r y, l.OK e r y)
    (c : ∀ t, (b.pick (pick t)).Late e w z l) :
    (b.reader e.st.U).Late e w z l := by
  refine h.monitor.late (Lit.valuable pad v) ok ?_
  intro x hx u ez B live
  have k := fun t => c t x hx u ez live
  exact ⟨fun i j g m n t => (k t).1 i j g m n, fun r hr => h.clear fun t => (k t).2 r hr⟩

end Laws

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spectrum
