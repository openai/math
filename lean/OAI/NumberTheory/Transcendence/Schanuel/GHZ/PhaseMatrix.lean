module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.FiniteStates

/-!
# Local drawings

Lightweight notation/proofs for specifying tensors and local
restriction kernels via updates of (unnormalized!) expectations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

/-- Read the tensor as a weight against a test function. -/
def read [Fintype X] (t f : X → ℂ) : ℂ := ∑ x, t x * f x

lemma read_at [Fintype X] (t : X → ℂ) (a : X) [DecidableEq X] :
    read t (fun x => if x = a then 1 else 0) = t a := by
  simp [read]

lemma read_ext [Fintype X] {t u : X → ℂ} (h : ∀ f, read t f = read u f) : t = u :=
  funext fun a => by rw [← read_at t a, ← read_at u a, h]

lemma read_mul [Fintype X] (t : X → ℂ) (c : ℂ) (f : X → ℂ) :
    read t (fun x => c * f x) = c * read t f := by
  simp_rw [read, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma read_pair [Fintype X] [Fintype Y] (t : X → ℂ) (u : Y → ℂ) (f : X × Y → ℂ) :
    read (tmul t u) f = read t (fun x => read u (fun y => f (x, y))) := by
  simp [read, Fintype.sum_prod_type, tmul, Finset.mul_sum, mul_assoc]

/-- Emit one tensor-coordinate per hidden label. -/
def draw [Fintype X] (p : X → Y) (w : X → ℂ) (y : Y) : ℂ :=
  ∑ x, if p x = y then w x else 0

lemma read_draw [Fintype X] [Fintype Y] (p : X → Y) (w : X → ℂ) (f : Y → ℂ) :
    read (draw p w) f = ∑ x, w x * f (p x) := by
  simp_rw [read, draw, Finset.sum_mul]
  rw [Finset.sum_comm]; simp

lemma read_emit [Fintype X] [Fintype Y] (p : X → Y) (f : Y → ℂ) :
    read (draw p 1) f = ∑ x, f (p x) := by simp [read_draw]

lemma draw_at [Fintype X] {p : X → Y} (h : Function.Injective p) (w : X → ℂ) (x : X) :
    draw p w (p x) = w x := by simp [draw, h.eq_iff]

lemma draw_one_ne [Fintype X] [Nonempty X] [Fintype Y] (p : X → Y) : draw p 1 ≠ 0 := by
  intro h
  have e := read_emit p 1
  rw [h] at e
  simpa [read] using e.symm

lemma draw_alg [Fintype X] (p : X → Y) {w : X → ℂ} (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hw : ∀ x, σ (w x) = w x) (y) :
    σ (draw p w y) = draw p w y := by
  simp [draw, apply_ite σ, hw]

section
variable {S : Type} {L : Layout S X} {M : Layout S Y}
variable [Fintype X] [Fintype Y]

lemma route_kernel {p : X → Y} {a : X → ℂ} (hp : L.Local M p)
    (ha : L.Pure a) :
    ∃ k : X × Y → ℂ, (L.prod M).Pure k ∧
      ∀ (t : X → ℂ) (u : Y → ℂ),
        (∀ f, read t (fun x => a x * f (p x)) = read u f) →
        ∀ y, ∑ x, t x * k (x,y) = u y := by
  refine ⟨_, (ha.pull (L.local_fst M)).mul <|
    Layout.pure_eq (hp.comp (L.local_fst M)) (L.local_snd M), ?_⟩
  intro t u h y
  exact (h _).trans (read_at u y)

lemma route (t : X → ℂ) (u : Y → ℂ) (p : X → Y) (a : X → ℂ)
    (hp : L.Local M p) (ha : L.Pure a)
    (h : ∀ f, read t (fun x => a x * f (p x)) = read u f) :
    L.Res t M u := by
  obtain ⟨k, hk, hk'⟩ := route_kernel hp ha
  exact (funext (hk' _ _ h)) ▸ Layout.res_kernel t hk

lemma send (p : X → Y) {t : X → ℂ} {u : Y → ℂ}
    (hp : L.Local M p)
    (h : ∀ f, read t (fun x => f (p x)) = read u f) :
    L.Res t M u :=
  route t u p _ hp (L.pure_const 1) fun f => by simpa using h f

end

lemma read_prod (t : Tile X) (u : Tile Y) (xy : X × Y) (f) :
    read ((t.prod u).gen.mat xy) f =
      read (t.gen.mat xy.1) (fun i => read (u.gen.mat xy.2) (fun j => f (i,j))) :=
  read_pair ..

lemma read_rows (t : Tile X) (e : Y ≃ X) (y : Y) (f) :
    read ((t.rows e).gen.mat y) f = read (t.gen.mat (e y)) f := rfl

lemma read_beside (t : Tile X) (u : Tile Unit) (x : X) (f) :
    read ((t.beside u).gen.mat x) f =
      read (t.gen.mat x) (fun i => read (u.gen.mat ()) (fun j => f (i,j))) :=
  read_pair ..

lemma read_vec [Fintype X] [Fintype Y] (A : Matrix X Y ℂ) (f) :
    read (ThermalPrice.vec A) f = ∑ x, read (A x) (fun y => f (x,y)) := by
  simp [read, ThermalPrice.vec, Fintype.sum_prod_type]

/-- Pairing produce the second tile by local processing of the first. -/
def Prints (t u : Tile X) : Prop :=
  t.pay = u.pay ∧
  ∃ (p : t.gen.portLayout.port → u.gen.portLayout.port) (a : t.gen.portLayout.port → ℂ),
    t.gen.portLayout.net.Local u.gen.portLayout.net p ∧
    t.gen.portLayout.net.Pure a ∧
    ∀ x f, read (t.gen.mat x) (fun i => a i * f (p i)) = read (u.gen.mat x) f

variable {t u v : Tile X}

lemma Prints.of (p : t.gen.portLayout.port → u.gen.portLayout.port)
    (pay : t.pay = u.pay) (hp : t.gen.portLayout.net.Local u.gen.portLayout.net p)
    (h : ∀ x f, read (t.gen.mat x) (fun i => f (p i)) = read (u.gen.mat x) f) :
    Prints t u :=
  ⟨pay, p, (fun _ => 1), hp, Layout.pure_const .., fun x f => by simpa using h x f⟩

lemma Prints.trans (h : Prints t u) (k : Prints u v) : Prints t v := by
  obtain ⟨e,p,a,hp,ha,H⟩ := h
  obtain ⟨e',q,b,hq,hb,J⟩ := k
  refine ⟨e.trans e', _, _, hq.comp hp, ha.mul (hb.pull hp), fun x f => ?_⟩
  rw [← J, ← H]
  simp [mul_assoc]

lemma Prints.rows (h : Prints t u) (e : Y ≃ X) : Prints (t.rows e) (u.rows e) := by
  obtain ⟨h,p,a,hp,ha,H⟩ := h
  exact ⟨h,p,a,hp,ha,fun y => H _⟩

lemma Prints.prod (h : Prints t u) {t' u' : Tile Y} (k : Prints t' u') :
    Prints (t.prod t') (u.prod u') := by
  obtain ⟨e,p,a,hp,ha,H⟩ := h
  obtain ⟨e',q,b,hq,hb,J⟩ := k
  refine ⟨congrArg₂ _ e e', _, _,
    (hp.comp (Layout.local_fst _ _)).prod (hq.comp (Layout.local_snd _ _)), ha.tmul hb,
    fun x f => ?_⟩
  rw [read_prod, read_prod, ← H]
  simp_rw [← J]
  simp [tmul, mul_assoc, read_mul]

lemma Prints.zip (t : Tile X) (t' : Tile Y) (w w' : Tile Unit) :
    Prints ((t.prod t').beside (w.beside w')) ((t.beside w).prod (t'.beside w')) := by
  let e := Equiv.prodProdProdComm t.gen.portLayout.port t'.gen.portLayout.port
    w.gen.portLayout.port w'.gen.portLayout.port
  apply Prints.of e (add_add_add_comm ..)
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩
  · intro x f
    unfold read
    refine Fintype.sum_equiv e _ _ fun z => congrArg₂ _ (mul_mul_mul_comm ..) rfl

lemma Prints.made (h : Prints t u) : u.Made t := by
  obtain ⟨e,p,a,hp,ha,H⟩ := h
  obtain ⟨k,hk,E⟩ := route_kernel (hp.map wall) (ha.map wall)
  exact ⟨e.symm, Matrix.of fun i j => k (i,j), hk.tp, by
    ext x y; exact E _ _ (H x) y⟩

lemma Prints.res (h : Prints t u) (z : Plane) [Fintype X] :
    (t.gen.portLayout.scene z X).Res (ThermalPrice.vec t.gen.mat)
      (u.gen.portLayout.scene z X) (ThermalPrice.vec u.gen.mat) := by
  obtain ⟨_,p,a,hp,ha,H⟩ := h
  refine route _ _ _ _ ((Layout.local_fst _ _).prod ((hp.map wall).comp
    (Layout.local_snd _ _))) ((ha.map wall).pull (Layout.local_snd _ _)) ?_
  intro f
  rw [read_vec, read_vec]
  exact Finset.sum_congr rfl fun x _ => H x (fun y => f (x,y))

section
variable (c : Config X)

def dark : X := c.encode.symm (fun _ => false)

@[simp]
lemma phase_dark (x : X) : c.phase x (dark c) = 1 := by
  simp [Config.phase, dark]

lemma phase_alg (x y : X) (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (c.phase x y) = c.phase x y := by
  rcases c.phase_sign x y with h | h <;> simp [h]

@[simp] lemma xor_xor' (x y : X) : c.xor (c.xor x y) y = x := by
  rw [c.xor_comm, c.xor_comm x, c.xor_xor]

def xorPerm (x : X) : Equiv.Perm X :=
  ⟨c.xor x, c.xor x, c.xor_xor x, c.xor_xor x⟩

variable [Fintype X] [Nonempty X]

def phaseMat : Matrix X X ℂ := Matrix.of c.phase

lemma phase_surj : Surj (phaseMat c) := by
  let B : Matrix X X ℂ := Matrix.of fun x y => c.phase y x / Fintype.card X
  have e : phaseMat c * B = 1 := by
    ext x y
    simp only [phaseMat, B, Matrix.mul_apply, Matrix.of_apply, ← mul_div_assoc,
      ← Finset.sum_div, c.autocorrelation, Matrix.one_apply]
    split <;> simp
  intro v
  exact ⟨_, (Matrix.mulVec_mulVec v (phaseMat c) B).trans (by simp [e])⟩

lemma phase_sub_surj [Fintype Y] {A : Matrix X Y ℂ}
    (p : X → Y) (h : ∀ x i, A x (p i) = c.phase x i) :
    Surj A := by
  intro v
  obtain ⟨w, rfl⟩ := phase_surj c v
  refine ⟨draw p w, funext fun x => ?_⟩
  calc
    _ = read (draw p w) (A x) := Finset.sum_congr rfl fun _ _ => mul_comm ..
    _ = _ := by
      simp_rw [read_draw, h]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..

end

lemma surj_unit [Fintype X] {v : X → ℂ} (h : v ≠ 0) :
    Surj (Matrix.of (fun _ : Unit => v)) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  change v x ≠ 0 at hx
  intro g
  exact ⟨fun y => if y = x then g () / v x else 0, funext fun ⟨⟩ => by
    simp [Matrix.mulVec, dotProduct, mul_div_cancel₀ _ hx]⟩

lemma fixed_uniform {t : Tile X}
    (h : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) x i, σ (t.gen.mat x i) = t.gen.mat x i) : t.Uniform :=
  fun σ => ⟨1, norm_one, by simp [h]⟩

lemma beside_uniform {t : Tile X} (h : t.Uniform) {w : Tile Unit}
    (k : w.Uniform) : (t.beside w).Uniform := by
  intro σ
  obtain ⟨a,ha,e⟩ := h σ
  obtain ⟨b,hb,e'⟩ := k σ
  refine ⟨a*b, by simp [ha,hb], fun x p => ?_⟩
  change σ (_ * _) = _
  rw [map_mul, e, e']
  exact mul_mul_mul_comm ..

variable [Fintype X] [Nonempty X]

lemma read_curtain (a b : ℝ) (x : X) (f) :
    read ((Tile.curtain X a b).gen.mat x) f = f (x,x) := by
  unfold read
  simp [Tile.curtain_mat]
  exact Fintype.sum_ite_eq' (x,x) f

lemma read_curtain_wing (a b : ℝ) (c : Config X) (x : X) (f) :
    read (((Tile.curtain X a b).wing c).gen.mat x) f =
      ∑ z, (c.phase x z / Real.sqrt (Fintype.card X)) * f (z,z) := by
  unfold read
  change ∑ i, (c.walsh * (Tile.curtain X a b).gen.mat) x i * f i = _
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Tile.curtain_mat, c.walsh_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact Fintype.sum_ite_eq' (z,z) _

lemma small_atom {r R : ℝ} (h : |r| ≤ R) : (PortLayout.atom r X).rad ≤ R :=
  (PortLayout.rad_atom_le ..).trans h

lemma small_prod {R : ℝ} {m n : PortLayout} (h : m.rad ≤ R) (k : n.rad ≤ R) :
    (m.prod n).rad ≤ R :=
  (PortLayout.rad_prod_le ..).trans (max_le h k)
