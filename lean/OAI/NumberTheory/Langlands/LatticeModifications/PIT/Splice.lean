module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul.OneArc
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Gilt
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ghost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reload
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Across markers at signed width

Reduce the two-marker switch to one dynamic kite: both endpoints
move first at their own marker to a form with just the marker and
a standard fresh payload at the exact width. Whisker the kite through
by this same payload. Thus only the kite itself uses low bank markers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply Haul Sack
open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I} {r : Region M}
  {Y : I → Tokens} {x : Qty} {t : ℝ}

private theorem uses_wr {a b : Batch M.N} {f : Tape M a b} {U} (h : f.Uses U r) (d) :
    (f.wr d).Uses U r := by
  let M' : Machine I := { bench := M.bench, R := M.R }
  let f' : MX M' a b := fun i _ => f.val i
  have k : f'.Uses (M := M') U r := Eventually.mono h fun _ t _ => t
  exact Eventually.mono (k.wr d) fun _ q => q ()

namespace Kite

variable {a b : Stamp M} {k : Kite M a b} {F : (I → Tokens) → Prop} {g : k.Flags}
  {d : Batch M.N} {w : I → Qty}

private theorem valid {u : Sack M} (c : u.Sailed s 0 t) (e : u.year = 0)
    (pad : 0 ≤ s.pad) (app : Approaches s.U s.F w x) (hd : Freight s w d)
    (k : u.Fit s d.use) :
    (u.wr w d).Valid s x (t * rank M s.U d) := by
  have m : Approaches s.U s.F (u.year+w) x := by simpa [e]
  exact (c.wr hd k (.from_approach m pad)).valid m

/-- Pulling the kite after the signed standard payload. -/
theorem Range.pull (h : k.Range s t r F g)
    (sa : a.sack.Sailed s 0 t) (sb : b.sack.Sailed s 0 t)
    (pad : 0 ≤ s.pad) (app : Approaches s.U s.F w x) (hd : Freight s w d)
    (fd : F d.use) (fy : F Y) (dis : ∀ᶠ i in s.U.f, Disjoint (d.use i) (Y i)) :
    Pull s x (t * rank M s.U d) Y r (fun _ => True) (a.sack.wr w d) (b.sack.wr w d) := by
  have run {u v} (cu : Sailed s u 0 t) (cv : Sailed s v 0 t) {f} (l : Arc s F u v f)
      (use : f.Uses s.U r) (eu : u.year = 0) (ev : v.year = 0) :
      Pull s x (t * rank M s.U d) Y r (fun _ => True) (u.wr w d) (v.wr w d) := by
    exact .step _ _
      (valid cu eu pad app hd (l.left fd)) trivial
      (valid cv ev pad app hd (l.right fd)) trivial
      (uses_wr use _) (.of_forall fun _ => by simp [Sack.wr,eu,ev])
      (l.wr cu.clean cv.clean hd fd) ⟨fy,dis⟩
  obtain ⟨l,m,p,q⟩ := h.support
  exact .trans
    (.trans (run sa h.left h.la l rfl rfl)
      (.symm (run h.center h.left h.lm m rfl rfl)))
    (.trans (run h.center h.right h.rm q rfl rfl)
      (.symm (run sb h.right h.rb p rfl rfl)))

/-- Minimal stamp for a sack. -/
private theorem issue {u : Sack M} {m} (h : u.FitsMono s Y m) (n : 0 ≤ t) :
    ∃ aux, (Stamp.mk (M := M) m aux).Ticket s t := by
  refine ⟨fun i => castAux _ (t / s.unit m i),
    h.ok.mono (fun _ k => ⟨k.1,k.2.1⟩),h.spare,h.allowed,?_⟩
  refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
  have p : 0 < s.unit m i := Scale.unit_pos ..
  dsimp only [Stamp.scale]
  rw [rank_cast _ (div_nonneg n p.le),mul_div_cancel₀ _ p.ne']

private theorem ballast {u : Sack M} {a : Stamp M} (h : u.FitsMono s Y a.mark)
    (fy : a.sack.Fit s Y) (ca : a.sack.box.Clean s.U) (hd : Freight s w d)
    (dis : ∀ᶠ i in s.U.f, Disjoint (d.use i) (Y i)) :
    (a.sack.wr w d).FitsMono s Y a.mark :=
  ⟨fy.wr ca hd.clean dis _,uniform_mono.wr ..,h.ok,h.allowed,h.spare⟩

private theorem draft (g : s.Adjusted) (k : Basin s F) (sp : RoleSpare s.U Y)
    (hx : s.F.supports x) :
    ∃ d : Batch M.N, Freight s (fun _ => x) d ∧ F d.use ∧ rank M s.U d = 1 ∧
      ∀ᶠ i in s.U.f, Disjoint (d.use i) (Y i) := by
  obtain ⟨W,p,e⟩ := k.early
  obtain ⟨_,h⟩ := g.stock.has_opening
  obtain ⟨Z,l,w⟩ := Tow.bearing h (p.union sp) (Wallet.const h.1 hx)
  refine ⟨.text M Z, Freight.text _ l.allowed l.spare.roleSpare w,?_,?_,?_⟩
  · rw [Batch.text, Batch.use_word]
    exact e (l.before.mono fun _ h _m _ t _ => h _ t)
      (l.fresh.mono fun _ t => t.symm.mono_left Finset.subset_union_left)
  · refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (.of_forall fun _ => ?_))
    rw [Batch.text, weight_word, Bench.rank_unit]
  · rw [Batch.text, Batch.use_word]
    exact l.fresh.mono fun _ t => t.mono_right Finset.subset_union_right

variable {B : Provider M}

theorem Reaches.law (R : Reaches s B) (law : GlideLaw s M)
    (g : s.Adjusted) (wealth : ∀ᶠ i in s.U.f, Spigot.Supply (M.bench i).rank) :
    Law s M := by
  intro Y _ o r hr x t u v pu pv m n a b
  have k := Tow.replenishes g
  constructor
  · rintro rfl
    exact pull_mono law k wealth o.spare g.pad hr pu pv a b
  intro hm hn
  have t0 : 0 ≤ t := ge_of_tendsto pu.converges (.of_forall (u.mass_nonneg s))
  obtain ⟨_,ca⟩ := issue a t0
  obtain ⟨_,cb⟩ := issue b t0
  obtain ⟨F,_,h⟩ := R ca cb hm hn hr
  have fy := h.field (a.ok.mono fun _ z => z.2.2)
    (b.ok.mono fun _ z => z.2.2) o.regular
  obtain ⟨d,l,fd,e,dis⟩ := draft (M := M) g h.la.toBasin o.spare pu.approaches.supports
  have app := Approaches.const (U := s.U) pu.approaches.supports
  have A := ca.sailed g.pad
  have C := cb.sailed g.pad
  have core := h.pull A C g.pad app l fd fy dis
  have av := valid A rfl g.pad app l (h.la.left fd)
  have cv := valid C rfl g.pad app l (h.rb.left fd)
  rw [e,mul_one] at core av cv
  exact .trans
    ((pull_mono law k wealth o.spare g.pad hr pu av a
      (ballast a (h.la.left fy) A.clean l dis)).mono fun _ _ => trivial)
    (.trans core
      ((pull_mono law k wealth o.spare g.pad hr cv pv
        (ballast b (h.rb.left fy) C.clean l dis) b).mono fun _ _ => trivial))

variable {f : Mill}

theorem Mill.Dynamic.ready [TowKit] (h : f.Dynamic) : Haul.Ready where
  law hp := (h hp).law (TowKit.glide _ _) hp.toAdjusted
    (.of_forall fun i => (hp.full i).supply)

theorem Mill.Dynamic.works [TowKit] [Crosswind] (h : f.Dynamic) : NorthWind.Works f := by
  let := h.ready
  intro I M s p hp
  exact ⟨(h.wide hp).flies, (h.wide hp).lift, fun w a b gl =>
    TowKit.glide s M hp a b w (.refl ..) (.of_forall fun _ => le_rfl) gl,
    (Ready.law hp).horizontal⟩

end Kite

theorem towKit_of [Crosswind]
    (H : ∀ {I} {M : Machine I} {s : Station I} {p : Lamps M}, Aboard s p → FloatClear s p) :
    TowKit where
  replenishes := Tow.replenishes
  glide s M := GlideNeutral.glide (by
    intro _ hp _ _ _ _ _ _ _ p q w g le _ hf
    exact (H hp).neutral hp p q w g le hf)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
