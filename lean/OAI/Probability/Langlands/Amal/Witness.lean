module

public import OAI.Probability.Langlands.Amal.Beacon
public import OAI.Probability.Langlands.Amal.Relay
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Packing probes
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac
open Slots Alg Filter
open scoped Topology

variable {Λ : Type} {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
local notation "S" => Slots Λ ℕ
local notation "K" => Cube S A

abbrev Shot := ℕ × Moment

/-- A probe with battery allocation. -/
structure Witness (E : Set K) where
  p : Moment → Test S A
  probe : Probe E p
  D : A
  norm : len A D = 1
  port : (i : Shot) → Port (p i.2).obj D
  separate {i j : Shot} (h : i ≠ j) (a b) :
    send (port i) a ≫ₐ send (port j) b = send (port j) b ≫ₐ send (port i) a

namespace Witness

@[no_expose] def encode : Shot × ℕ ↪ ℕ :=
  ⟨_,(Countable.exists_injective_nat _).choose_spec⟩

def mine (i : Shot) : ℕ ↪ ℕ := ⟨fun k => encode (i,k),fun _ _ h =>
  (Prod.mk.inj (encode.injective h)).2⟩

def slot (i : Shot) : ℕ ↪ ℕ := (mine i).trans (if i.1 = 0 then evens else odds)

theorem apart {i j : Shot} (h : i ≠ j) :
    Disjoint (Set.range (slot i)) (Set.range (slot j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  have k : mine j y ≠ mine i x := fun e => h (Prod.mk.inj (encode.injective e.symm)).1
  simp only [slot,Function.Embedding.trans_apply] at he
  split at he <;> split at he <;> simp only [evens_apply,odds_apply] at he <;> omega

omit [Abel A] [Measured A] [Tensor A] in
theorem push_base {X : A} (f : Arr S X X) :
    Alg.push (color (.refl _)) f = f := by
  rw [show color (Function.Embedding.refl ℕ) = MonoidHom.id S from
    MonoidHom.ext fun _ => color_refl _,Alg.push_id]

omit [Tensor A] in
theorem project_base (z : K) : project (.refl _) z = z := by
  refine cube_ext fun t => ?_
  rw [obs_project,Test.push,push_base]

variable {E : Set (Cube (Slots Λ ℕ) A)} (w : Witness E)
variable {X : A} (e e' : ℕ ↪ ℕ) (P Q : Port w.D X)

def pulse (i : Shot) (x : Arr S (w.p i.2).obj (w.p i.2).obj) : Arr S w.D w.D :=
  relay (w.port i) (Alg.push (place fun _ => slot i) x)

def wave (i : Shot) : Arr S w.D w.D := w.pulse i (w.p i.2).f

def route (e : ℕ ↪ ℕ) (P : Port w.D X) (i : Shot)
    (x : Arr S (w.p i.2).obj (w.p i.2).obj) : Arr S X X :=
  relay P (Alg.push (color e) (w.pulse i x))

def signal (e : ℕ ↪ ℕ) (P : Port w.D X) (i : Shot) : Arr S X X :=
  w.route e P i (w.p i.2).f

def carrier (e : ℕ ↪ ℕ) (P : Port w.D X) (k : ℕ) : Set (Arr S X X) :=
  {a | ∃ m x, a = w.route e P (k,m) x}

theorem signal_base (i : Shot) :
    w.signal (.refl _) (.refl _) i = w.wave i := by rw [signal,route,push_base,relay_refl,wave]

theorem pulse_add (i : Shot) (x y) : w.pulse i (x+y) = w.pulse i x + w.pulse i y := by
  simp [pulse]

theorem pulse_atom (i : Shot) (s a) :
    w.pulse i (atom s a) = atom (place (fun _ => slot i) s) (send (w.port i) a) := by
  simp [pulse]

theorem route_add (i : Shot) (x y) :
    w.route e P i (x+y) = w.route e P i x + w.route e P i y := by
  simp [route,pulse_add]

theorem route_atom (i : Shot) (s a) :
    w.route e P i (atom s a) =
      atom (place (fun _ => slot i) (color e s)) (send P (send (w.port i) a)) := by
  simp [route,pulse_atom,place_color]

def Compatible (P Q : Port w.D X) : Prop :=
  P = Q ∨ ∀ a b, send P a ≫ₐ send Q b = send Q b ≫ₐ send P a

theorem route_comm {P Q : Port w.D X}
    {i j : Shot} (h : i ≠ j) (c : w.Compatible P Q) (x y) :
    w.route e P i x ≫ₐ w.route e' Q j y = w.route e' Q j y ≫ₐ w.route e P i x := by
  induction x using Alg.ind with
  | add => simp only [route_add,Mor.add_seq,Mor.seq_add, *]
  | atom =>
    induction y using Alg.ind with
    | add => simp only [route_add,Mor.add_seq,Mor.seq_add, *]
    | atom =>
      rw [route_atom,route_atom,atom_seq,atom_seq,place_comm (fun _ => apart h)]
      rcases c with rfl | c
      · rw [← send_seq,← send_seq,w.separate h]
      · rw [c]

theorem carrier_comm {P Q : Port w.D X}
    {k k' : ℕ} (h : k ≠ k') (c : w.Compatible P Q)
    (x) (hx : x ∈ w.carrier e P k) (y) (hy : y ∈ w.carrier e' Q k') :
    x ≫ₐ y = y ≫ₐ x := by
  obtain ⟨_,_,rfl⟩ := hx
  obtain ⟨_,_,rfl⟩ := hy
  exact w.route_comm e e' (fun a => h (Prod.mk.inj a).1) c _ _

theorem wave_comm (i j : Shot) : w.wave i ≫ₐ w.wave j = w.wave j ≫ₐ w.wave i := by
  by_cases h : i = j
  · rw [h]
  rw [← signal_base,← signal_base w j]
  exact w.route_comm _ _ h (.inl rfl) _ _

variable [TensorMeasured A]

theorem beacon (hx : len A X = 1) (k : ℕ) :
    Beacon (project e ⁻¹' E) (fun m => w.signal e P (k,m)) (w.carrier e P k) := by
  refine Beacon.make w.probe hx e (fun m => w.route e P (k,m))
    (fun m x => ⟨m,x,rfl⟩) (by simp [route,pulse,relay_seq]) ?_
  intro m W T y
  rw [route,Env.rk_relay _ _ w.norm hx,Env.rk_push,pulse,
    Env.rk_relay _ _ (w.p m).len_one w.norm,Env.rk_place]

theorem beacon_base (k : ℕ) :
    Beacon E (fun m => w.wave (k,m)) (w.carrier (.refl _) (.refl _) k) := by
  simpa [signal_base,funext project_base] using w.beacon (.refl _) (.refl _) w.norm k

end Witness

end OAI.Probability.Langlands.Amal
