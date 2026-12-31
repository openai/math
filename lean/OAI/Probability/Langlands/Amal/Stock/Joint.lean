module

public import OAI.Probability.Langlands.Amal.Stock.Points
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Joint rank laws of the placed projectors
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open scoped NumberTheory.Langlands.Ac
namespace Stock

open NumberTheory.Langlands

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
local notation "K" => Cube S A


variable {W : World A} (s : Stock Λ W)
variable {E : Set (Cube (Slots Λ ℕ) A)} (w : Witness E)

open Bridge

def cellAt (ij : ℕ × ℕ) := Grid.cell ij.1 ij.2

omit [Tensor A] [TensorMeasured A] in
/-- Simultaneous events. -/
def eventAt (E : Set K) (l : List (ℕ × ℕ)) : Set K :=
  {x | ∀ ij ∈ l, project (cellAt ij) x ∈ E}

abbrev loomObj := Bridge.obj s.row.obj (s.post w)

variable {v : Ctx Bool}

/-- Bookkeeping datum reducing edge placements to slot evaluation. -/
structure Stage (i : v.pos → ℕ) where
  X : A
  norm : len A X = 1
  seat : edge.Emb v → Port w.D X
  compatible (e f) : w.Compatible (seat e) (seat f)
  pal : Set ℕ
  cover (e : edge.Emb v) : Set.range (cellAt (coords i e)) ⊆ pal
  T : Env S A
  iid : Env.IID s.row pal T
  iso : IsoA (v.eval (s.loomObj w)) (T.obj ⊗ₒ X)
  knot (e : edge.Emb v) (m : Shot) :
    Bridge.place (s.a w m) e ≫ₐ iso.hom =
      iso.hom ≫ₐ T.eval (.id A) (w.signal (cellAt (coords i e)) (seat e) m)

namespace Stage

variable {s w} {i : v.pos → ℕ} (r : s.Stage w i)

def eval (x : Arr S r.X r.X) : Mor (v.eval (s.loomObj w)) (v.eval (s.loomObj w)) :=
  r.iso.hom ≫ₐ r.T.eval (.id A) x ≫ₐ r.iso.inv

theorem eval_seq (x y) : r.eval (x ≫ₐ y) = r.eval x ≫ₐ r.eval y := by simp [eval]

theorem eval_aid : r.eval (aid _) = aid _ := by simp [eval]

theorem eval_rk (x) (h : Colors r.pal x) :
    (len A).rk (r.eval x) = s.fixed.rk W x := by
  rw [← s.rk_col,← r.iid.rk_full s.iid h]
  exact rk_iso r.iso r.iso (by simp [eval]; rfl)

def lane (e) := w.signal (cellAt (coords i e)) (r.seat e)

def bed (e) := w.carrier (cellAt (coords i e)) (r.seat e)

theorem eval_lane (e m) : r.eval (r.lane e m) = Bridge.place (s.a w m) e := by
  rw [eval,lane,← Mor.seq_assoc,← r.knot,Mor.seq_assoc,r.iso.hom_inv,Mor.seq_aid]

theorem lane_colors (e m) : Colors r.pal (r.lane e m) := by
  unfold lane Witness.signal Witness.route
  generalize w.pulse _ _ = x
  induction x using Alg.ind with
  | add _ _ h k => rw [push_add,map_add]; exact .add h k
  | atom => rw [push_atom,relay_atom]; exact .atom ((colors_color_range ..).trans (r.cover e)) _

theorem bed_comm (e f) {k l : ℕ} (h : k ≠ l) :
    ∀ x ∈ r.bed e k, ∀ y ∈ r.bed f l, x ≫ₐ y = y ≫ₐ x :=
  w.carrier_comm _ _ h (r.compatible e f)

theorem lane_beacon (e k) :
    Beacon (project (cellAt (coords i e)) ⁻¹' E)
      (fun m => r.lane e (k,m)) (r.bed e k) :=
  w.beacon _ _ r.norm k

variable (z : s.Points w)

theorem aim (e k) :
    Aim late (fun m => r.eval (r.lane e (k,m))) (Bridge.place z.p e) := by
  simp only [eval_lane]; exact (z.ha k).place_map _

include r in
theorem commute (e f : edge.Emb v) :
    Bridge.place z.p e ≫ₐ Bridge.place z.p f = Bridge.place z.p f ≫ₐ Bridge.place z.p e := by
  apply (r.aim z e 0).commute₂ (r.aim z f 1)
  intro m n
  rw [← eval_seq,← eval_seq,r.bed_comm e f zero_ne_one _ ((r.lane_beacon e 0).mem m)
    _ ((r.lane_beacon f 1).mem n)]

def zone (n : ℕ) : Set (Arr S r.X r.X) :=
  {y | ∀ k < n, ∀ e, ∀ x ∈ r.bed e k, x ≫ₐ y = y ≫ₐ x}

private theorem combine (es : List (edge.Emb v)) (n : ℕ) :
    ∃ f : Moment → Arr S r.X r.X,
      Beacon (eventAt E (es.map (coords i))) f (r.zone n) ∧
      Aim late (fun m => r.eval (f m)) (es.map (Bridge.place z.p)).prod ∧
      (∀ m, Colors r.pal (f m)) := by
  induction es generalizing n with
  | nil =>
    rw [List.map_nil,List.map_nil,List.prod_nil,
      show eventAt E [] = Set.univ from Set.ext fun _ => by simp [eventAt]]
    refine ⟨fun _ => aid _,Beacon.univ r.norm (fun _ _ _ _ _ => by simp),
      ?_,fun _ => colors_aid⟩
    simp only [eval_aid]; exact Aim.aid_const
  | cons e es ih =>
    obtain ⟨f,h,a,c⟩ := ih (n+1)
    rw [List.map_cons,List.map_cons,List.prod_cons,
      show ∀ j l, eventAt E (j :: l) =
        project (cellAt j) ⁻¹' E ∩ eventAt E l from by intros; ext; simp [eventAt]]
    have co : ∀ x ∈ r.bed e n, ∀ y ∈ r.zone (n+1), x ≫ₐ y = y ≫ₐ x :=
      fun x hx _ hy => hy n (by omega) e x hx
    refine ⟨fun m => r.lane e (n,m) ≫ₐ f m,
      (r.lane_beacon e n).seq h ?_ co, ?_, fun m => (r.lane_colors _ _).seq (c m)⟩
    · intro x hx y hy k hk g u hu
      rw [← Mor.seq_assoc,r.bed_comm g e hk.ne _ hu _ hx,Mor.seq_assoc,
        hy _ (by omega) _ _ hu,Mor.seq_assoc]
    · simp only [eval_seq]
      have h₁ (m l) : r.eval (r.lane e (n,m)) ≫ₐ r.eval (f l) =
          r.eval (f l) ≫ₐ r.eval (r.lane e (n,m)) := by
        rw [← eval_seq,← eval_seq,co _ ((r.lane_beacon e n).mem m) _ (h.mem l)]
      rw [Mor.mul_def,← (r.aim z e n).commute₂ a h₁]
      exact (r.aim z e n).seq a h₁

include r in
theorem law (ν : Spectrum s.paper) (es : List (edge.Emb v)) :
    (len A).rk (es.map (Bridge.place z.p)).prod =
      ν.μ.real (eventAt E (es.map (coords i))) := by
  obtain ⟨f,h,a,c⟩ := combine r z es 0
  apply tendsto_nhds_unique a.rank
  exact (h.capture ν (W := W) rfl s.fixed_mass).congr fun m => (r.eval_rk _ (c m)).symm

end Stage
end Stock
end OAI.Probability.Langlands.Amal
