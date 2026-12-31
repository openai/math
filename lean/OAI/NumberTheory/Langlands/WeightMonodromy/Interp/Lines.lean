module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Bi
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Block
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Cartridge

/-!
# Winding line-directions

Resolve each input trace as the scalar product of two line-directions
on matched panes. Addresses are low forward and high inverse in the
wire convention, then inverted to evaluate matrix coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Block

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

namespace Input

open ArithmeticGeometry.Langlands

variable (X : Input p)

/-- Fix a trace factorization with uniformly good basis witnesses. -/
def key : Bi.Factor X.ρ := Classical.choice (Bi.nonempty_factor X.ρ)

/-- Real mode indices. -/
abbrev Index := Fin X.key.n

/-- All axes (including dummy 0). -/
abbrev Axis := Fin (X.key.n+1)

def action (m : ℕ) : (X.ρ.level m).G →* Matrix X.ι X.ι (D p m) :=
  (X.ρ.carries_level X.geom.isContinuous m).liftHom

lemma action_proj (m : ℕ) (g : AbsGal ℚ) :
    X.action m ((X.ρ.level m).proj g) = X.ρ.red m g :=
  GField.Carries.liftHom_proj ..

def coeff : Side → X.Index → Matrix X.ι X.ι ℤ_[p]
  | .low => X.key.pair.low
  | .high => X.key.pair.high

def vector (s : Side) (g : AbsGal ℚ) : X.Index → ℤ_[p] :=
  fun i => Bi.read (X.coeff s i) (X.ρ g)

def linear (s : Side) (m : ℕ) : Matrix X.ι X.ι (D p m) →+ (X.Index → D p m) where
  toFun M i := Bi.read ((X.coeff s i).map (PadicInt.toZModPow m)) M
  map_zero' := by ext; simp [Bi.read]
  map_add' := by intros; ext; simp [Bi.read,mul_add,Finset.sum_add_distrib]

/-- Direction from an element of level Galois group. -/
def dir (s : Side) {m : ℕ} (g : (X.ρ.level m).G) : X.Index → D p m :=
  X.linear s m (X.action m g)

lemma dir_proj (s : Side) (m : ℕ) (g : AbsGal ℚ) (i) :
    X.dir s ((X.ρ.level m).proj g) i = PadicInt.toZModPow m (X.vector s g i) := by
  simp [dir,action_proj,ZpMatRep.red_apply,linear,vector,Bi.read]

lemma product {m : ℕ} (g h : (X.ρ.level m).G) :
    X.dir .high h ⬝ᵥ X.dir .low g⁻¹ = (X.action m (h * g⁻¹)).trace := by
  obtain ⟨a, rfl⟩ := (X.ρ.level m).surjective_proj g
  obtain ⟨b, rfl⟩ := (X.ρ.level m).surjective_proj h
  rw [← map_inv, ← map_mul, action_proj, dotProduct]
  simp only [dir_proj, ← map_mul, ← map_sum]
  rw [show ∑ i, X.vector .high b i * X.vector .low a⁻¹ i =
    (X.ρ (b*a⁻¹)).trace from (X.key.pair.identity b a⁻¹).trans (by rw [map_mul])]
  generalize b*a⁻¹ = z
  simp [ZpMatRep.red_apply, Matrix.trace]

lemma action_trace {m : ℕ} {a b : (X.ρ.level m).G} (e : IsConj a b) :
    (X.action m a).trace = (X.action m b).trace := by
  obtain ⟨c,rfl⟩ := isConj_iff.mp e
  rw [map_mul,Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]

lemma matched {m : ℕ} {g h : (X.ρ.level m).G} {q} (hq : q ∈ X.good) (j : ℕ)
    (e : IsConj ((X.ρ.level m).proj (fr q)^j) (h*g⁻¹)) :
    X.dir .high h ⬝ᵥ X.dir .low g⁻¹ = PadicInt.toZModPow m (X.a q j) := by
  rw [product, ← action_trace _ e, ← map_pow, action_proj, a_red _ hq]

end Input

namespace Cartridge

open Tiles

variable {X : Input p} {m : ℕ} {Q K : ℝ} {d : ℕ}

/-- Line-direction at one pane. -/
def line (c : Cartridge X m) (s : Side) (b : Band) (i : (c.pix s b).pane) :
    X.Index → D p m :=
  X.dir s (c.wire s b i)⁻¹

theorem Valid.line_pair {c : Cartridge X m} (hc : c.Valid Q K d)
    {b e : Band} (hb : b.Good) (he : e.Good)
    {i j} {elev : Shot} (low : elev.start = .low)
    (good : elev.p ∈ X.good)
    (area : 0 < elev.area ((c.pix .low b).shape i) ((c.pix .high e).shape j)) :
    c.line .high e j ⬝ᵥ c.line .low b i =
      PadicInt.toZModPow m (X.a elev.p elev.j) := by
  obtain ⟨x,y,f,g,h⟩ := hc.works.law.witness _ _ _ area
  simp only [line,wire,id_eq,inv_inv,hc.label _ hb _ _ f,hc.label _ he _ _ g]
  apply X.matched good
  refine ((hc.frob good).pow _).trans ?_
  rw [Joins,low] at h
  obtain ⟨k,rfl⟩ := h
  have pow (z : c.L.K.Z) (n : ℕ) : (z ^ n).2 = z.2 ^ n :=
    map_pow (MonoidHom.snd (Multiplicative ℝ) c.L.K.G) z n
  simp only [Sky.disp,Prod.snd_mul,pow,map_mul,map_pow,map_inv]
  refine IsConj.trans ((isConj_iff.mpr ⟨c.proj k,rfl⟩).pow _) ?_
  exact isConj_iff.mpr ⟨c.proj x.2,rfl⟩

end Cartridge

open Lab

variable {X : Input p} {m : ℕ}

/-- Instantiate an observation at an address. -/
def listen {A B : Alphabet} (r : (X.Index → D p m) → Port B A)
    (s : Side) (g : (X.ρ.level m).G) : Port B A :=
  r (X.dir s g⁻¹)

structure Receivable (A B : ALab finiteKit)
    (r : (X.Index → D p m) → Port B.lab A.lab) : Prop where
  additive v (x y : A) : ((r v).get (x+y) : B) = ((r v).get x : B) + ((r v).get y : B)
  affine v w (x : A) : ((r (v+w)).get x : B) + ((r 0).get x : B) =
    ((r v).get x : B) + ((r w).get x : B)

variable {A B : ALab finiteKit} {r : (X.Index → D p m) → Port B.lab A.lab}

lemma Receivable.constant (h : Receivable A B r) (v) :
    Receivable A B (fun _ : X.Index → D p m => r v) :=
  ⟨fun _ => h.additive v, fun _ _ _ => rfl⟩

theorem Receivable.reading (h : Receivable A B r) (s : Side) :
    Winding.IsReading X.ρ m (X.ρ.level m) Set.univ A B
      (fun g => (listen r s g).piece) := by
  let a (v) : A →+ B :=
    { toFun := (r v).get
      map_zero' := by
        let f : A → B := (r v).get
        apply add_left_cancel (a := f 0)
        simpa using (h.additive v 0 0).symm
      map_add' := h.additive v }
  let part : (X.Index → D p m) →+ (A →+ B) :=
    { toFun := fun v => a v - a 0
      map_zero' := sub_self _
      map_add' := by
        intro v w
        have e : a (v+w) + a 0 = a v + a w := AddMonoidHom.ext (h.affine v w)
        rw [eq_sub_iff_add_eq.mpr e]
        abel }
  refine ⟨part.comp (X.linear s m), a 0, ?_⟩
  intro σ _ x y
  simp only [listen, ← map_inv, Input.dir, Input.action_proj, Port.piece_apply,
    AddMonoidHom.coe_comp, Function.comp_apply]
  change _ ↔ (a 0 + (a _ - a 0)) x = (a 0 + (a _ - a 0)) y
  rw [add_sub_cancel]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
