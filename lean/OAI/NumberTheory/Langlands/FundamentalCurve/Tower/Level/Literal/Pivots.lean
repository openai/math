module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Script

/-!
# Fresh spectators give simultaneous pivots
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ED Division

variable {d : Type} {C : Type} [CommRing C]

variable {S : Type} [CommRing S]

instance : Inhabited Dial := ⟨⟨1,0,0,1,by simp⟩⟩

lemma transform (a b c d : C) (h : IsUnit (a*d-b*c)) {s t : C} (hst : IsCoprime s t) :
    IsCoprime (a*s+b*t) (c*s+d*t) := by
  obtain ⟨u,v,e⟩ := hst
  obtain ⟨q,r⟩ := isUnit_iff_exists_inv.mp h
  refine ⟨q*(d*u-c*v),q*(a*v-b*u),?_⟩
  linear_combination (u*s+v*t) * r + e

lemma shiftedFresh {f : C →+* S} {z : S} (h : Trop.FreshParam f z)
    {a b : C} (hab : IsCoprime a b) (t : C) :
    IsUnit (f a + f b * (z + f t)) := by
  have hu := h 2 ![a+b*t,b] (by
    rw [show Set.range ![a+b*t,b] = {a+b*t,b} from by ext; simp [or_comm, eq_comm]]
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]; exact hab.add_mul_left_left _)
  simp [Fin.sum_univ_two] at hu
  convert hu using 1
  ring

variable {k : Type} [Field k] [Algebra k C] [Algebra k S] (f : C →ₐ[k] S)

def mapRoute (r : Framed.Route d C) : Framed.Route d S :=
  fun W x => Units.map f.toMonoidHom (r W x)

lemma walk_mapRoute (r : Framed.Route d C) (W l) :
    Framed.walk (mapRoute f r) W l = Units.map f.toMonoidHom (Framed.walk r W l) := by
  induction l generalizing W with
  | nil => simp [Framed.walk]
  | cons x l ih => rw [Framed.walk, Framed.walk, map_mul, ih]; rfl

lemma Script.jump_mapRoute (g : Script (d → ℚ)) (r : Framed.Route d C) :
    g.jump (mapRoute f r) = Units.map f.toMonoidHom (g.jump r) := by
  simp only [jump, walk_mapRoute, map_div]

variable [Division] [Fintype d] [Algebra K0 k]
variable {p : Framed k d C} {r : Framed.Route d C} {D : Dial} {z : C}

lemma Dial.rel.map (h : D.rel p z r) : D.rel (p.map f) (f z) (mapRoute f r) := by
  intro W x s t
  change f (r W x).val = _
  rw [h]
  simp [s,t]

lemma Dial.rel.unique {r' : Framed.Route d C} (h : D.rel p z r) (h' : D.rel p z r') :
    r = r' :=
  funext fun W => funext fun x => Units.ext (by rw [h,h'])

lemma Dial.fromFresh (p : Framed k d C) (D : Dial) (t : C)
    {u : S} (h : Trop.FreshParam f.toRingHom u) :
    ∃ r, D.rel (p.map f) (u + f t) r := by
  let j := (algebraMap k C).comp (algebraMap K0 k)
  have e : IsUnit (j D.a * j D.d - j D.b * j D.c) := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (isUnit_iff_ne_zero.mpr D.det).map j
  refine ⟨fun W x =>
    (shiftedFresh h (transform _ _ _ _ e (p.coprime W x)) t).unit, ?_⟩
  intro W x s t
  simp [j,s,t]

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
