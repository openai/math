module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Bill
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.StallProof
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Move
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Device.Box

/-!
# Charged pairs tested through Quality
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open FundamentalCurve Trop Forms _root_.CategoryTheory
open scoped Ac
open ED ArithmeticIntersections Arith Scope
variable [Division]
  {C : Ac.{0}} [Tensor C] {U S : Scope C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {R R₁ R₂ : Arith} {P : U.Paint R} {P₁ : S.Paint R₁} {P₂ : S.Paint R₂}
  {d : ℕ} {X Y : C}

variable {ι : Type} [Fintype ι] {B : CommAlgCat.{0} k}
  {a : Device P X ι} {q : Key k₀ B U X} {p : Framed k ι B}

lemma works (mass : U.sys.mass X = 1) (many : ManyUnits k B)
    (mount : a.Mounts q p) (live : q.Live P) : (a.stall q).Works p where
  rank := (bundle_mass ..).trans mass
  many := many
  fam := ⟨_, ink_valid P k₀, mount.horiz⟩
  based := mount.based
  acts := live
  reads := mount.reads

omit [Algebra K0 k] in
lemma Mirrors.takes {M : Type} [Ring M] [Algebra k M] {m : Meter k M} {act : B →ₐ[k] M}
    (h : Mirrors q P m act) : (a.stall q).Takes m act :=
  ⟨h.priced, h.rat, h.height⟩

variable {x : Port P P₁} {y : Port P P₂} {s t : Shoot k₀ P d}

lemma Shoot.Lit.wired (h : s.Lit) : s.a.Wired :=
  (works h.mass h.many h.mount h.live).rat

lemma Shoot.Lit.site (x : Port P P₁) (h : s.Lit) : 0 < (P₁.bundle s.X).rank := by
  change 0 < R₁.rank _
  rw [bundle_mass, ← x.j.e.mass_eq, h.mass]
  exact one_pos

lemma blend_pair {f : s.B ⟶ B} {g : t.B ⟶ B}
    {r : Key k₀ B S (s.X ⊗ₒ t.X)} {gauge : Framed k (Spread d) B}
    (hf : ∀ b, r.op (f b) = (s.q.shift x.j).op b ▷ₐ S.i t.X)
    (hg : ∀ b, r.op (g b) = S.i s.X ◁ₐ (t.q.shift y.j).op b)
    (h : gauge.Splits (s.p.map f.hom) (t.p.map g.hom)) :
    Blend r gauge (s.q.shift x.j) s.p (t.q.shift y.j) t.p := by
  intro W W' V V' a b
  have e : gauge.eval (Division.box a b) = f (s.p.eval a) * g (t.p.eval b) := h a b
  rw [e, mul_comm, map_mul, Mor.mul_def, hf, hg]
  exact wr_seq_wl ..

variable [Points k] [Points.FramesAPI k]

lemma tag_total {f : s.B ⟶ B} {g : t.B ⟶ B} {gauge : Framed k (Spread d) B}
    (h : gauge.Splits (s.p.map f.hom) (t.p.map g.hom)) :
    tag gauge = total s t f g := by
  have e (b i) :
      gauge.phi (slip b i) = Phi.map f (s.pt b i) + Phi.map g (t.pt b i) := by
    rw [slip, direct, h.phi, Framed.phi_map, Framed.phi_map]
    rfl
  unfold tag total
  simp only [e]

variable [HavePricing] [Division.Laws] [PencilExtension.{0}] [Framed.FlatProductLaw]
  [Points.HeightAPI k] [R₁.Coherent] [R₂.Coherent]

public theorem snaps {π : Iris R}
    (side : Side k₀ x y) (quality : Quality k₀ π x y)
    (flow : ∀ (B : CommAlgCat.{0} k), ManyUnits k B →
      ∀ {L : Type} [Lattice L] [Nonempty L] (r : LatticeData k B L), Flows r) :
    Snaps k₀ π x y := by
  rintro d s t hs ht _ ⟨B, f, g, r, M, _, _, act, m, m', D, many, hf, hg, mir, mir', lift, rfl⟩ N hN
  obtain ⟨_, bs⟩ := hs.bright
  obtain ⟨_, bt⟩ := ht.bright
  obtain ⟨F, hF, test⟩ := quality bs bt
  obtain ⟨gauge, h⟩ := Framed.FlatProductLaw.exists_splits many (s.p.map f.hom) (t.p.map g.hom)
  have blend : Blend _ _ _ _ _ _ := blend_pair hf hg h
  obtain ⟨c, hc, sc⟩ := Device.left blend (hs.mount.move x.carries)
    (side t ht).2 (ht.site x)
  obtain ⟨c', hc', sc'⟩ := Device.right blend (side s hs).1 (hs.site y)
    (ht.mount.move y.carries)
  have mass : S.sys.mass (s.X ⊗ₒ t.X) = 1 := by
    rw [← x.j.e.mass_eq, U.sys.mass_tensor, hs.mass, ht.mass, mul_one]
  have u := works mass many hc mir.live
  have v := works mass many hc' mir'.live
  have hh (n : ℕ) : 0 < n →
      ∃ i, Sweeps (c.stall r) (c'.stall r) (span N n) i ∧
        Eddy n i F (blur s.a.A t.a.A (span N n) n) := by
    intro hn
    rw [show span N n = ((16 * N^2 * n^2 : ℕ) : ℝ) by simp [span]]
    exact test blend rfl rfl hs.mount hs.wired ht.mount ht.wired
      hc u.rat mir.live sc hc' v.rat mir'.live sc' n _ (by positivity)
  choose! i sweeps eddy using hh
  rw [← tag_total h] at lift
  exact ⟨F, i, hF, eddy, sweeps_pay u v mir.takes mir'.takes sweeps lift (flow B many)⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
