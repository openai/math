module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Spark
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Gleam

/-!
# Local advertisements entail the spark laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r s : Reed A) {X : B.R.N}

structure Gloss (c : Backdrop T) : Prop where
  law : (c.seat A).ApertureLaw
  display {X : B.R.N} (p : Profile c.sky.G) {w : NNReal} (hw : p.mass < w)
    {x : r.Pan X} (hk : r.Local c.q x) (hx : r.slot (puff c p) X ≤ x) :
    ∃ v : Profile c.sky.G, v.mass = x.colen ∧ v.moment = r.thermal x ∧
      ∃ ink : Vial A w X, T.axis r.x ink = r.stamp w x ∧ Advert c A ink p v

omit [A.Valid] in
theorem high_walls : s.wall (r.high s) = r.x ∧ s.wall (!(r.high s)) = r.y := by
  have a := r.ne
  have b := s.ne
  unfold wall high
  generalize r.x = x, r.y = y, s.x = u, s.y = v at *
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]

theorem sojourn_gold_den (c : Backdrop T) (w : NNReal) (p : Profile c.sky.G) (X) :
    s.sojourn (r.high s) (gold c A w p X) = r.den w (puff c p) X := by
  rw [sojourn, (r.high_walls s).1, gold, axis_tint]
  rfl

theorem sojourn_gold_net (c : Backdrop T) (w : NNReal) (p : Profile c.sky.G) (X) :
    s.sojourn (!(r.high s)) (gold c A w p X) = r.net w (puff c p) X := by
  rw [sojourn, (r.high_walls s).2, gold, axis_tint]

variable [HaveUnaryGerm] [T.ProductLaws] [LengthComplete B.R.G]

theorem spark_of_gloss (hgl : ∀ q, ∃ c : Backdrop T, c.q = q ∧ c.Valid ∧ r.Gloss c) :
    r.Spark s where
  deep {X q p f} hp hf {w} hw {x} hk hx := by
    obtain ⟨c,rfl,_,h⟩ := hgl q
    obtain ⟨o,ho⟩ := aligned c
    obtain ⟨p,rfl⟩ := hp
    obtain ⟨f,rfl⟩ := hf
    rw [mass_inflate, mass_inflate] at hw
    have wp : p.mass < w := lt_of_le_of_lt (le_add_of_nonneg_right f.mass_nonneg) hw
    obtain ⟨v,hm,ht,ink,hi,ha⟩ := h.display p wp hk hx
    refine ⟨puff c v, (mass_inflate ..).trans hm, (moment_inflate ..).trans ht, ?_⟩
    intro z d _ hd
    change r.ray s w (puff c f) x z d = gleam _ (puff c v) (puff c f) z
    have he : s.sojourn (r.high s) ink = r.stamp w x := by
      rw [sojourn, (r.high_walls s).1]
      exact hi
    rw [ray, ← he, ← sojourn_gold_net, gleam_puff]
    exact s.deep_ray ho ha hw (deep_puff c hd)
  buried {q p f} hp hf {w} hw X {z d} _ hd := by
    obtain ⟨c,rfl,_,h⟩ := hgl q
    obtain ⟨o,ho⟩ := aligned c
    obtain ⟨p,rfl⟩ := hp
    obtain ⟨f,rfl⟩ := hf
    rw [mass_inflate,mass_inflate] at hw
    have k := s.buried_le ho hw h.law (buried_puff c hd) X
    rw [sojourn_gold_den, sojourn_gold_net] at k
    exact k

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
