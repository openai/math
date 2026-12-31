module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}


lemma layer_auto {n : ℕ} {C : Ac.{0}} [Abel C] {X : Vtx n → C} {H L : ∀ v, Sb (X v)}
    (hl : ∀ v, H v ≤ L v) (e k) : LayerTest X e H L k := by
  have le : layerCut X H k ≤ layerCut X L k := Sb.prodPi_le_prodPi.mpr fun _ => hl _
  refine inf_le_left.trans (le.trans ?_)
  cases k
  · exact le_rfl
  · exact le_sup_left

variable [Serre.Available.{0}]

lemma gap_of_vert {n : ℕ} {X : Board M D n}
    (hl : ∀ v, Subtle s o.lamp (o.room (X.obj v) false) (o.room (X.obj v) true))
    (k) : o.gapFee s X k := by
  have test := (haze s.U (fun i => (o.lamp i).film)).gap_test
    (fun i v => glow _ (X.obj v).box i) (fun i _ _ e => o.map (X.map e.le) i)
    (fun i v => o.room (X.obj v) false i) (fun i v => o.room (X.obj v) true i) k
  rw [haze.cost_eq] at test
  refine test.mp (layer_auto (fun v => ?_) _ _)
  exact (haze.cut_le _ _ _ _).mpr (hl v)

variable [AddCommGroup D]

lemma thin_vertex (w : Ward s o.duo h B)
    {b : Sheet M.N D} {m} (hb : Marked s m b) (live : h.Live b.tag)
    (dust : HasMass s m b.box 0) :
    Subtle s o.lamp (o.room b false) (o.room b true) := by
  have wh := w.rates.white (w.rates.zone live)
  exact (Meter.short (o.rate b false) (o.rate b true)).dust w.toAnchor wh hb
    (w.toAnchor.wealth.forms (hb.toClear.onBook wh.nonneg)) dust
    (fun _ m _ => w.rates.bounded live _ _ m)

lemma null_cube (w : Ward s o.duo h B) {n : ℕ} (n0 : n = 0)
    {X : Board M D n} {x : Context M D}
    (rk : rank M s.U (X.obj ⊥).box = 0)
    (p : FreeParcel s (X.obj ⊥))
    (cx : x.OK s) (u : x.Use s (X.obj ⊥).box.use)
    (l : (X.wl x.sheet).Live h) :
    ∀ k, o.gapFee s (X.wl x.sheet) k := by
  apply gap_of_vert
  intro v
  subst n
  rw [show v = ⊥ from funext (fun i => Fin.elim0 i)]
  apply thin_vertex w (cx.marked_mul p u) (l ⊥)
  simpa only [rk,mul_zero] using! cx.hasMass.mul p

lemma relief (w : Ward s o.duo h B)
    {n : ℕ} {d : Fin n → D} {x : Context M D}
    (sep : o.Separates s s.Open h d)
    (p : FreeParcel s ((reliefBoard M d).obj ⊥))
    (cx : x.OK s) (u : x.Use s ((reliefBoard M d).obj ⊥).box.use)
    (l : ((reliefBoard M d).wl x.sheet).Live h)
    (k) : o.gapFee s ((reliefBoard M d).wl x.sheet) k := by
  let X := (reliefBoard M d).wl x.sheet
  have m := cx.marked_mul p u
  have wh := w.rates.white (w.rates.zone (l ⊥))
  let g := Meter.long (fun v => o.rate (X.obj v) false) (fun v => o.rate (X.obj v) true) k
  let R := Office.forms _ (X.obj ⊥).box
  have pay : Thin s o.lamp (g.claim R) :=
    g.waive w.toAnchor wh m (w.toAnchor.wealth.forms (m.toClear.onBook wh.nonneg))
      (fun _ hm hz => sep.sep (a := x.sheet.tag.yaw) (x := (X.obj ⊥).tag.width)
        (fun v => l v) _ _ hm hz k)

  apply Tendsto.congr' _ pay
  filter_upwards with i
  have e : (fun v v' (e : Edge v v') => o.map (X.map e.le) i) = (fun _ _ _ => aid _) := by
    funext v v' e
    change o.map ((MX.id _ _).wl _) _ = _
    rw [MX.wl_id]
    exact o.map_id _ _
  rw [e]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
