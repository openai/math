module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Letters
public import OAI.NumberTheory.Transcendence.Exponential.Instructions.Ported

/-!
# Decoding at a saving place

Here H letters will be localized motions. Decode those to pure
spine actions. X,Y letters decode (up to rank) to routed steps,
accessing only a small part of the spine, and reading only probes.

Conclude that decoded words are close in rank to `Ported` families.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

set_option synthInstance.maxSize 1024

variable (P : Config)


open Fintype

/-- Y-coordinates of the local section in a tile (using the effective
head, i.e. already applying the Galois permutation at this mode). -/
def localY (h : P.H) (xy : P.L.XY) := (P.tile h).val * P.baseChart.lo (xy,h)

/-- Rank budget hypotheses (discharged later). -/
structure Tight : Prop where
  hits (d : P.Addr) (a : d.Arg) :
    P.Hits d.i d.k (P.coeff d a false) (P.aim d)
  kick (d : P.Addr) (a : d.Arg) (b : Bool) (h : P.H) (xy : P.L.XY) :
    P.Hits d.i d.k (P.coeff d a b) (P.localY h xy)
  x (d : P.Addr) (a : d.Arg) (b : Bool) (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n
  y (d : P.Addr) (b : Bool) (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window
  xFee : card (P.V × P.L.Lens) * P.dust + P.fee ≤ P.rate
  yFee : card P.L.Axis * P.dust ≤ P.rate
  fee : P.fee ≤ P.rate

abbrev Wire (m : ℕ) := Bool → Matrix (P.Spine m) (P.Spine m) ℂ

variable (m : ℕ) (E : P.B.W → ℂ) (M : P.Mode)
variable (w : P.Wire m) (d : P.Addr)

def saveMotion (b : Bool) := (P.sys E M.σ).wire (w b) (P.chart m M.σ).edge

def Respects :=
  ∀ b j i, w b j i ≠ 0 → (P.chart m M.σ).center j = (P.chart m M.σ).center i

def saveDecoder {E} (hE : P.Sep E) : P.Decoder m :=
  P.decoder m ((P.chart m M.σ).basis (P.sys E M.σ) (P.sonde hE M))

def head (j : P.Spine m) : P.H :=
  P.deck.gal M.σ j.1

abbrev Ported (cost : ℝ) (f : d.Arg → P.ModelMat m) :=
  Braid.Ported (fun _ => ()) (fun _ => P.B.reads M.pad d.i d.k) cost f

section Slide

def slide (go : P.H → P.L.XY → P.L.XY)
    (phase : P.H → P.L.XY → P.B.Reads d.i → ℂ) : P.ModelMat m :=
  P.parade m (route
    (fun s => (go (P.head m M s.2) s.1, s.2))
    (fun s => diagonal (fun z => phase (P.head m M s.2) s.1
      (P.B.reads M.pad d.i d.k (z.2 ∘ Prod.swap)))))

lemma sig_swap_injective :
    Function.Injective (fun i : P.B.Sig => i ∘ Prod.swap) :=
  fun _ _ h => funext fun c => congrFun h c.swap

lemma port_slide (go : d.Arg → P.H → P.L.XY → P.L.XY)
    (phase : d.Arg → P.H → P.L.XY → P.B.Reads d.i → ℂ) :
    P.Ported m M d (logCard P.H)
      (fun a => P.slide m M d (go a) (phase a)) := by
  refine ⟨P.H, inferInstance, inferInstance, le_rfl,
    (fun h a r => .of fun u' u =>
      if u' = (u.1, go a h u.2) then phase a h u.2 r else 0),
    (fun h => .of fun j' j => if h = P.head m M j ∧ j' = j then 1 else 0), ?_⟩
  rintro a i' ⟨z',x'⟩ j' i ⟨z,x⟩ j
  rw [Fintype.sum_eq_single (P.head m M j)]
  swap
  · intro h hn; simp [hn]
  simp only [of_apply, slide, parade, reindex_apply, submatrix_apply, relabel, Equiv.coe_fn_symm_mk,
    route_apply, diagonal_apply, Prod.mk.injEq, P.sig_swap_injective.eq_iff, and_true,
    true_and, mul_ite, mul_one, mul_zero]
  by_cases h : i' = i
  · subst i'
    simp only [and_true, ↓reduceIte, ← ite_and]
    exact if_congr (and_assoc.trans (and_comm.trans and_assoc)) rfl rfl
  · simp [h]

def serve (v : Matrix (P.Spine m) (P.Spine m) ℂ) : P.ModelMat m :=
  P.parade m (.of fun (z',s') (z,s) =>
    if s'.1 = s.1 ∧ z' = z then v s'.2 s.2 else 0)

lemma port_serve (v : Matrix (P.Spine m) (P.Spine m) ℂ) :
    P.Ported m M d (logCard P.H) (fun _ => P.serve m v) := by
  refine ⟨Unit, inferInstance, inferInstance, ?_, fun _ _ _ => 1, fun _ => v, ?_⟩
  · rw [logCard_unit]; exact logCard_nonneg _
  rintro a i' ⟨z',x'⟩ j' i ⟨z,x⟩ j
  simp only [serve, parade, reindex_apply, submatrix_apply, relabel, Equiv.coe_fn_symm_mk,
    of_apply, Prod.mk.injEq, P.sig_swap_injective.eq_iff, and_true, one_apply,
    Fintype.sum_unique, ite_mul, one_mul, zero_mul, ← ite_and]
  exact if_congr ⟨fun h => ⟨h.2.2,h.2.1,h.1⟩, fun h => ⟨h.2.2,h.2.1,h.1⟩⟩ rfl rfl

end Slide

variable (a : d.Arg)

def plan : Letter → P.ModelMat m
  | .X b => P.slide m M d
      (fun h xy => (xy.1 + (P.sys E M.σ).dx (P.dirX d a b) (P.frame h), xy.2))
      (fun h xy => P.response M d.i (P.coeff d a b) (P.localY h xy))
  | .Y b => P.slide m M d
      (fun h xy => (xy.1, xy.2 + P.L.dy (P.frame h) (P.dirY d b)))
      (fun _ _ _ => 1)
  | .H b => P.serve m (w b)

lemma port_plan (l) :
    P.Ported m M d (logCard P.H) (fun a => P.plan m E M w d a l) := by
  cases l <;> simp only [plan]
  case X => exact P.port_slide ..
  case Y => exact P.port_slide ..
  case H => exact P.port_serve ..

lemma port_play :
    P.Ported m M d (8 * logCard P.H) (fun a => play (P.plan m E M w d a)) := by
  rw [← play_count]
  exact Braid.Ported.list_prod (g := fun l a => P.plan m E M w d a l)
    (fun l _ => P.port_plan ..)

variable {E}

lemma save_decode (hE : P.Sep E) (hw : P.Respects m M w)
    (ht : P.Tight) (l) :
    RankErr P.rate
      ((P.saveDecoder m M hE).change (P.saveDecoder m M hE)
        (P.cmd m E M.σ d a (P.saveMotion m E M w) l))
      (P.plan m E M w d a l) := by
  rw [saveDecoder, decode]
  cases l
  case H b =>
    rw [cmd, saveMotion, Chart.decode_wire _ _ _ _ (hw b), plan, serve]
    exact (RankErr.refl _).mono P.rate_pos.le
  case Y b =>
    rw [cmd, plan, slide]
    simp only [diagonal_one]
    apply RankErr.reindex
    exact ((P.chart m M.σ).decode_Y (P.sys E M.σ) (P.dirY d b) (P.sonde hE M)
      (fun _ _ _ => ht.y d b _ _ _)).mono ht.yFee
  case X b =>
    rw [cmd, plan, slide]
    apply RankErr.reindex
    apply RankErr.mono _ ht.xFee
    let act (s : P.Shell m) :=
      P.diagResponse M d.i d.k (P.coeff d a b) (P.localY (P.head m M s.2) s.1)
    refine (P.chart m M.σ).decode_X (P.sys E M.σ) (P.dirX d a b) (P.sonde hE M)
      (fun _ _ _ => ht.x d a b _ _ _) P.fee_nonneg (w := act) (fun s => ?_)
    rw [Chart.kick, Chart.xStep, Matrix.mul_assoc]
    exact P.sense hE M _ _ _ _ (ht.kick d a b (P.head m M s.2) s.1)

lemma save_decodes (hE : P.Sep E) (hw : P.Respects m M w)
    (ht : P.Tight) :
    RankErr (8 * P.rate)
      ((P.saveDecoder m M hE).change (P.saveDecoder m M hE)
        (play (P.cmd m E M.σ d a (P.saveMotion m E M w))))
      (play (P.plan m E M w d a)) := by
  rw [← play_count, play, play, Coord.change_list_prod]
  exact RankErr.list_prod fun _ _ => P.save_decode m M w d a hE hw ht _

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
