module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.LiftedGates
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SingularDrift
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Pricing at stage

Transfer along Load and gate algebra.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT Filter Topology

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] {F : ThermalInput} [F.Policy]
  {X Y Z : Track F} {m : ℕ}

namespace Cart

variable {c : Cart m X} {d : Cart m Y}
  {p q : F.room c.reel} {x y : ∀ j, Dome F.C F.Bin (X j)}

lemma Load.pair (h : c.Load x p)
    {z : ∀ j, Dome F.C F.Bin (Y j)} {r : F.room d.reel} (k : d.Load z r) :
    (c.pair d).Load (fun j => x j ⊠ z j) (p ⊠ r) :=
  (ThermalInput.Paint.pack h k).congr (.of_forall fun _ => (run_par ..).symm)

lemma Load.turn (h : c.Load x p) (e : ∀ j, X j ⇝ Y j) :
    (c.turn (fun j => invG (e j))).Load (fun j => run (e j) (x j)) p := by
  apply ThermalInput.Paint.congr h
  apply Eventually.of_forall
  intro j
  change _ = run (invG (e j) ⨟ _) _
  rw [run_seq, run_inv]

lemma Load.dist (h : c.Load x p) (k : c.Load y q) :
    Tendsto (fun j => dist (x j) (y j) / F.unit m) F.u (𝓝 (dist p q)) := by
  simpa only [dist_run] using ThermalInput.Paint.dist h k

variable {g h : FourierGates X}

lemma Usable.lineup (hg : c.Usable g) : c.Lineup g (c.cog g) := by
  rw [cog, dite_eq_left hg]; exact hg.2.choose_spec

lemma certify {a : c.Port ⇝ c.Port}
    (hf : ∀ j, BoundedSurj (g j)) (ha : c.Lineup g a) :
    c.Usable g ∧ c.cog g = a := by
  have r : c.Usable g := ⟨hf,a,ha⟩
  exact ⟨r, WireLimit.Arrow.ext fun j => (r.lineup j).trans (ha j).symm⟩

lemma Load.act (l : c.Load x p) (hg : c.Usable g) :
    c.Load (fun j => run (glide (g j)) (x j)) (c.act g p) := by
  apply (ThermalInput.Paint.perform l c.birth c.birth (c.cog g)).congr
  apply Eventually.of_forall
  intro j
  rw [hg.lineup j, run_seq, run_inv, run_seq]

lemma Load.fee (l : c.Load x p) (hg : c.Usable g) :
    Tendsto (fun j => fare (x j) (g j) / F.unit m) F.u (𝓝 (c.fee p g)) :=
  (l.act hg).dist l

/-- Every cart has a loaded base. -/
lemma loaded (c : Cart m X) : ∃ x p, c.Load x p := by
  obtain ⟨p,h⟩ := ThermalInput.paint_exists (x := c.Port.o) c.birth 0
    (Eventually.of_forall fun j => (dist_self (c.Port.o j)).le)
  exact ⟨fun j => run (invG (c.board j)) (c.Port.o j), p,
    h.congr (.of_forall fun j => (run_inv' (c.board j) _).symm)⟩

lemma Load.usable (l : c.Load x p) (hf : ∀ j, BoundedSurj (g j)) {K : ℝ}
    (k : ∀ᶠ j in (F.u : Filter F.J), fare (x j) (g j) ≤ K) :
    c.Usable g := by
  let gate j := invG (c.board j) ⨟ glide (g j) ⨟ c.board j
  refine ⟨hf, ⟨gate, ?_⟩,fun _ => rfl⟩
  obtain ⟨_,_,hl,_⟩ := l
  obtain ⟨M,t⟩ := hl.bounded
  refine ⟨M + (F.ratio * K + M), ?_⟩
  filter_upwards [t,k] with j ht hk
  let o : Dome F.C F.Bin ((c.Port.obj j).val) := c.Port.o j
  let b := run (c.board j) (x j)
  let e := invG (c.board j) ⨟ glide (g j) ⨟ c.board j
  have hb : Dist.dist (run e b) b ≤ K := by
    rw [show run e b = run (c.board j) (run (glide (g j)) (x j)) by
      unfold e b; rw [run_seq,run_inv,run_seq]]
    rw [show b = run (c.board j) (x j) from rfl,dist_run]
    exact hk
  refine le_trans (mul_le_mul_of_nonneg_left
    (dist_triangle4 (run e o) (run e b) b o) F.ratio_pos.le) ?_
  rw [dist_run,dist_comm o b,add_assoc,mul_add,mul_add]
  exact add_le_add ht (add_le_add (mul_le_mul_of_nonneg_left hb F.ratio_pos.le) ht)

lemma Load.deal (l : c.Load x p) (hf : ∀ j, BoundedSurj (g j)) {r : ℝ}
    (h : ∀ᶠ j in (F.u : Filter F.J), fare (x j) (g j) / F.unit m ≤ r) :
    c.Deal p g r :=
  let u := l.usable hf (h.mono fun _ k => (div_le_iff₀ (F.unit_pos _)).mp k)
  ⟨u,le_of_tendsto (l.fee u) h⟩

lemma basis (c : Cart m X) : c.Usable 1 ∧ c.cog 1 = idG := by
  apply certify (fun _ => .one)
  intro j
  change idG = _ ⨟ glide 1 ⨟ _
  rw [glide_one]
  circuit

@[simp] lemma act_one (p : F.room c.reel) : c.act 1 p = p := by
  rw [act, c.basis.2, Reel.perform_id]

lemma Usable.compose (hg : c.Usable g) (hh : c.Usable h) :
    c.Usable (g*h) ∧ c.cog (g*h) = c.cog h ⨟ c.cog g := by
  apply certify (fun j => (hg.1 j).mul (hh.1 j))
  intro j
  change F.hatch (c.cog h) j ⨟ F.hatch (c.cog g) j = _
  rw [hg.lineup,hh.lineup,glide_mul (hg.1 j) (hh.1 j)]
  circuit

lemma Usable.mul (hg : c.Usable g) (hh : c.Usable h) : c.Usable (g*h) :=
  (hg.compose hh).1

lemma act_mul (hg : c.Usable g) (hh : c.Usable h) (p : F.room c.reel) :
    c.act (g*h) p = c.act g (c.act h p) := by
  rw [act,(hg.compose hh).2]
  exact Reel.perform_seq c.birth c.birth c.birth _ _ _

lemma Usable.inv (hg : c.Usable g) : c.Usable g⁻¹ := by
  refine ⟨fun j => (hg.1 j).inv, invG (c.cog g), fun j => ?_⟩
  change invG (F.hatch (c.cog g) j) = _
  rw [hg.lineup, Pi.inv_apply, glide_inv (hg.1 j)]
  circuit

lemma dist_act (g : FourierGates X) (p q : F.room c.reel) :
    dist (c.act g p) (c.act g q) = dist p q := by
  rw [act, Reel.dist_perform,div_self (Reel.shrink_pos _).ne',one_mul]

lemma Deal.one (p : F.room c.reel) : c.Deal p 1 0 :=
  ⟨c.basis.1, by simp [fee]⟩

lemma Deal.mul {a b : ℝ} (hg : c.Deal p g a) (hh : c.Deal p h b) :
    c.Deal p (g*h) (a+b) := by
  refine ⟨hg.usable.mul hh.usable, ?_⟩
  rw [fee, act_mul hg.usable hh.usable,add_comm]
  exact (dist_triangle _ (c.act g p) _).trans (add_le_add
    ((dist_act g _ _).trans_le hh.le) hg.le)

lemma fee_inv (hg : c.Usable g) (p : F.room c.reel) : c.fee p g⁻¹ = c.fee p g := by
  rw [fee, ← dist_act g, ← act_mul hg hg.inv, mul_inv_cancel, act_one,dist_comm]
  rfl

lemma Deal.inv {a : ℝ} (hg : c.Deal p g a) : c.Deal p g⁻¹ a :=
  ⟨hg.usable.inv,(fee_inv hg.usable p).trans_le hg.le⟩

lemma Deal.weaken {a b : ℝ} (hg : c.Deal p g a) (h : a ≤ b) : c.Deal p g b :=
  ⟨hg.usable,hg.le.trans h⟩

variable {k : FourierGates Y}

lemma Usable.parallel (hg : c.Usable g) (hk : d.Usable k) :
    (c.pair d).Usable (g.both k) ∧
    (c.pair d).cog (g.both k) = c.cog g ⨷ d.cog k := by
  apply certify (fun j => (hg.1 j).par (hk.1 j))
  intro j
  change F.hatch (c.cog g) j ⨷ F.hatch (d.cog k) j =
    invG (c.board j ⨷ d.board j) ⨟ glide ((g j).par (k j)) ⨟ (c.board j ⨷ d.board j)
  rw [hg.lineup,hk.lineup,glide_par (hg.1 j) (hk.1 j)]
  circuit

lemma act_both (hg : c.Usable g) (hk : d.Usable k) (p : F.room c.reel) (r : F.room d.reel) :
    (c.pair d).act (g.both k) (p ⊠ r) = c.act g p ⊠ d.act k r := by
  rw [act,(hg.parallel hk).2]
  exact Reel.perform_par c.birth c.birth d.birth d.birth _ _ _ _

lemma fee_left (hg : c.Usable g) (r : F.room d.reel) :
    (c.pair d).fee (p ⊠ r) (g.both 1) = c.fee p g := by
  rw [fee,act_both hg d.basis.1,act_one,dist_pack_right]
  rfl

lemma fee_right (hg : c.Usable g) (r : F.room d.reel) :
    (d.pair c).fee (r ⊠ p) (FourierGates.both 1 g) = c.fee p g := by
  rw [fee,act_both d.basis.1 hg,act_one,dist_pack_left]
  rfl

lemma Deal.left {a} (hg : c.Deal p g a) (r : F.room d.reel) :
    (c.pair d).Deal (p ⊠ r) (g.both 1) a :=
  ⟨(hg.usable.parallel d.basis.1).1, (fee_left hg.usable r).trans_le hg.le⟩

lemma Deal.right {a} (hg : c.Deal p g a) (r : F.room d.reel) :
    (d.pair c).Deal (r ⊠ p) (FourierGates.both 1 g) a :=
  ⟨(d.basis.1.parallel hg.usable).1, (fee_right hg.usable r).trans_le hg.le⟩

lemma usable_of_left (hf : ∀ j, BoundedSurj (g j)) (h : (c.pair d).Usable (g.both 1)) :
    c.Usable g := by
  obtain ⟨x,p,l⟩ := c.loaded
  obtain ⟨y,r,v⟩ := d.loaded
  obtain ⟨b,hb⟩ := exists_gt ((c.pair d).fee (p ⊠ r) (g.both 1))
  apply l.usable hf (K := b * F.unit m)
  filter_upwards [((l.pair v).fee h).eventually (ge_mem_nhds hb)] with j hj
  apply (div_le_iff₀ (F.unit_pos _)).mp
  change dist (run (glide ((g j).par 1)) (x j ⊠ y j)) _ / _ ≤ _ at hj
  rw [glide_par (hf j) .one,glide_one,run_par,run_id,dist_pack_right] at hj
  exact hj

lemma deal_of_left (hf : ∀ j, BoundedSurj (g j)) {a} {r : F.room d.reel}
    (h : (c.pair d).Deal (p ⊠ r) (g.both 1) a) :
    c.Deal p g a :=
  let u := usable_of_left hf h.usable
  ⟨u,(fee_left u r).symm.trans_le h.le⟩

end Cart

variable {n k : ℕ}

/-- Transport across registers and their chosen coordinates. -/
def Transit (c : Cart m X) (d : Cart n Y) (e : ∀ j, X j ⇝ Y j)
    (p : F.room c.reel) (q : F.room d.reel) : Prop :=
  ∃ a : c.Port ⇝ d.Port,
    (∀ j, F.hatch a j = invG (c.board j) ⨟ e j ⨟ d.board j) ∧
    Reel.perform c.birth d.birth a p = q

namespace Transit

variable {c : Cart m X} {d : Cart n Y} {b : Cart k Z}
  {e : ∀ j, X j ⇝ Y j} {f : ∀ j, Y j ⇝ Z j}
  {p : F.room c.reel} {q : F.room d.reel} {r : F.room b.reel}

lemma refl (c : Cart m X) (p : F.room c.reel) : Transit c c (fun _ => idG) p p := by
  refine ⟨idG,fun j => ?_, Reel.perform_id _ _⟩
  change idG = invG (c.board j) ⨟ _ ⨟ _
  circuit

lemma trans (h : Transit c d e p q) (l : Transit d b f q r) :
    Transit c b (fun j => e j ⨟ f j) p r := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨s,l,rfl⟩ := l
  refine ⟨a ⨟ s,fun j => ?_,Reel.perform_seq ..⟩
  change F.hatch a j ⨟ F.hatch s j = _
  rw [h,l]
  circuit

lemma symm (h : Transit c d e p q) :
    Transit d c (fun j => invG (e j)) q p := by
  obtain ⟨a,h,rfl⟩ := h
  refine ⟨invG a,fun j => ?_,?_⟩
  · change invG (F.hatch a j) = _
    rw [h]
    circuit
  · rw [← Reel.perform_seq, show a ⨟ invG a = idG by circuit, Reel.perform_id]

lemma same (h : Transit c d e p q) {e' : ∀ j, X j ⇝ Y j}
    (he : ∀ j, e j = e' j) : Transit c d e' p q := (funext he) ▸ h

lemma pair (h : Transit c d e p q) {X' Y' : Track F}
    {c' : Cart m X'} {d' : Cart n Y'} {e' : ∀ j, X' j ⇝ Y' j}
    {p' : F.room c'.reel} {q' : F.room d'.reel}
    (l : Transit c' d' e' p' q') :
    Transit (c.pair c') (d.pair d') (fun j => e j ⨷ e' j) (p ⊠ p') (q ⊠ q') := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨s,l,rfl⟩ := l
  refine ⟨a ⨷ s,fun j => ?_,Reel.perform_par ..⟩
  change F.hatch a j ⨷ F.hatch s j =
    invG (c.board j ⨷ c'.board j) ⨟ (e j ⨷ e' j) ⨟ d.board j ⨷ d'.board j
  rw [h,l]
  circuit

lemma turn (c : Cart m X) (p : F.room c.reel) (e : ∀ j, X j ⇝ Y j) :
    Transit c (c.turn (fun j => invG (e j))) e p p := by
  refine ⟨idG,fun j => ?_,Reel.perform_id _ _⟩
  change idG = _ ⨟ _ ⨟ invG (e j) ⨟ c.board j
  circuit

lemma strict {d : Cart m Y}
    (g : c.reel ⇝ d.reel) (s : Reel.Strict g)
    (hg : ∀ j, F.hatch (g.g m) j = invG (c.board j) ⨟ e j ⨟ d.board j) :
    Transit c d e p (run g p) :=
  ⟨g.g m,hg, Reel.perform_gate _ _ _ (fun i _ => s i) p⟩

lemma swap (c : Cart m X) (d : Cart m Y) (p : F.room c.reel) (q : F.room d.reel) :
    Transit (c.pair d) (d.pair c) (fun _ => swapG) (p ⊠ q) (q ⊠ p) := by
  rw [← run_swap p q]
  apply strict _ (fun _ => Reel.Square.swap)
  intro j
  change swapG = invG (c.board j ⨷ d.board j) ⨟ swapG ⨟ d.board j ⨷ c.board j
  circuit

lemma assoc (c : Cart m X) (d : Cart m Y) (b : Cart m Z)
    (p : F.room c.reel) (q : F.room d.reel) (r : F.room b.reel) :
    Transit ((c.pair d).pair b) (c.pair (d.pair b)) (fun _ => assocG)
      ((p ⊠ q) ⊠ r) (p ⊠ q ⊠ r) := by
  rw [← run_assoc p q r]
  apply strict _ (fun _ => Reel.Square.assoc)
  intro j
  change assocG = invG ((c.board j ⨷ d.board j) ⨷ b.board j) ⨟
    assocG ⨟ c.board j ⨷ d.board j ⨷ b.board j
  circuit

lemma dist (h : Transit c d e p q) {p' : F.room c.reel} {q' : F.room d.reel}
    (k' : Transit c d e p' q') :
    dist q q' = Reel.shrink n / Reel.shrink m * dist p p' := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨s,l,rfl⟩ := k'
  rw [show a = s from WireLimit.Arrow.ext (fun j => (h j).trans (l j).symm)]
  exact Reel.dist_perform ..

lemma act {g : FourierGates X} (hg : c.Usable g) (p : F.room c.reel) :
    Transit c c (fun j => glide (g j)) p (c.act g p) :=
  ⟨_,hg.lineup,rfl⟩

lemma certify {g : FourierGates X} {p' : F.room c.reel} (hf : ∀ j, BoundedSurj (g j))
    (h : Transit c c (fun j => glide (g j)) p p') :
    c.Usable g ∧ c.act g p = p' := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨u,e⟩ := Cart.certify hf h
  rw [← e]
  exact ⟨u,rfl⟩

lemma relaunch (h : Transit c d e p q) (p' : F.room c.reel) :
    ∃ q', Transit c d e p' q' :=
  let ⟨_,h,_⟩ := h; ⟨_,_,h,rfl⟩

lemma cost (h : Transit c d e p q)
    {g : FourierGates X} (hg : c.Usable g)
    {v : FourierGates Y} (hv : ∀ j, BoundedSurj (v j) ∧
      glide (v j) = invG (e j) ⨟ glide (g j) ⨟ e j) :
    d.Usable v ∧ d.fee q v = Reel.shrink n / Reel.shrink m * c.fee p g := by
  obtain ⟨q',t⟩ := h.relaunch (c.act g p)
  obtain ⟨u,e⟩ := certify (fun j => (hv j).1)
    ((h.symm.trans ((act hg p).trans t)).same (fun j => (hv j).2.symm))
  rw [Cart.fee,e]
  exact ⟨u,t.dist h⟩

lemma deal {d : Cart m Y} {q : F.room d.reel} (h : Transit c d e p q)
    {g : FourierGates X} {a} (hg : c.Deal p g a)
    {v : FourierGates Y} (hv : ∀ j, BoundedSurj (v j) ∧
      glide (v j) = invG (e j) ⨟ glide (g j) ⨟ e j) :
    d.Deal q v a := by
  obtain ⟨u,k⟩ := h.cost hg.usable hv
  rw [div_self (Reel.shrink_pos _).ne',one_mul] at k
  exact ⟨u,k.trans_le hg.le⟩

end Transit

lemma Cart.load_ofReel {r : Reel F.sea.Reg} {p : F.room r}
    {x : ∀ j, Dome F.C F.Bin ((r.obj m).obj j).val}
    (h : F.Paint m x p) (b : r.birth ≤ m) : (Cart.ofReel r b).Load x p :=
  h.congr (.of_forall fun j => (run_id (x j)).symm)

lemma Cart.load_delay {r : Reel F.sea.Reg} {d : ℕ} (b : (r.delay d).birth ≤ m)
    {x : ∀ j, Dome F.C F.Bin ((r.obj (m-d)).obj j).val}
    {p : F.room r} (h : F.Paint (m-d) x p) :
    (Cart.ofReel (r.delay d) b).Load x (Reel.pause d p) := by
  rw [Reel.pause_eq b]
  exact h.perform (Reel.back b) b idG

variable (F) (m : ℕ) [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  (Q : Type) [Finite Q] [Nonempty Q] [F.Admit Q]

def snow : QuantumRegister F m Q m :=
  ⟨white F m Q, frost F Q, fun t => Cart.load_ofReel (F.paint_tile Q m t t) _⟩

def delayedQuantumRegister (d : ℕ) (hd : d ≤ m) : QuantumRegister F m Q (m-d) :=
  ⟨lateWhite F m Q d hd, fun t => Reel.pause d (frost F Q t),
    fun t => Cart.load_delay _ (F.paint_tile Q _ t t)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
