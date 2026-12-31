module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Dip
public import OAI.NumberTheory.Langlands.AG.EStamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tone
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.DipCompat

/-!
# Rattle roof: lustrous frame and compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG CategoryTheory JetRing

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {X : Space R.k} {G : GD X} {A B : R.Alg} {l : ℕ∞}
  {i : R.I} {a : TipData R.n R.E}

variable (h : (r.tip i).info = some a) (m : a.Mode)

def oldTone (g : S.Actor 1 A) : A :=
  S.tone i (.inl (m.leg h)) m.e m.high g

def newTone (j : r.dst.Actor 1 A) : A :=
  r.dst.tone i (.inl ((r.tip i).leg (m.leg h))) m.e m.high j

def Lustre (e : EStamp G) (p : 1 ≤ l)
    (t : R.Coord A) (q : S.inputs A)
    (x : S.atlas l A) (y : r.dst.atlas l A)
    {s : X A} (w : e.L.val.sheaf.obj s) : Prop :=
  ∃ (u v : R.Coord A) (z : A) (b : e.L.val.Frame s),
    t = u*v ∧ r.Dip h p m t u v q x y z ∧
    (e.e.hom.app s b.vec : A) = core.proj R.p A (m.dye t u v) ∧ w = z • b.vec

namespace Lustre

variable {h m} {e : EStamp G} {p : 1 ≤ l}
  {t : R.Coord A} {q : S.inputs A}
  {x x' : S.atlas l A} {y y' : r.dst.atlas l A}
  {s s' : X A} {w : e.L.val.sheaf.obj s}

lemma forget (g : Lustre h m e p t q x y w) {k} (lo : 1 ≤ k) (le : k ≤ l) :
    Lustre h m e lo t q ((S.forget le).app x) ((r.dst.forget le).app y) w := by
  obtain ⟨u,v,z,b,ht,d,c,rfl⟩ := g
  exact ⟨_,_,_,_,ht,d.forget lo le,c,rfl⟩

lemma map (g : Lustre h m e p t q x y w) (f : A ⟶ B) {s'} (eq : X.map f s = s') :
    Lustre h m e p (R.line.map f t) (S.inputs.map f q) ((S.atlas _).map f x)
      ((r.dst.atlas _).map f y) (e.L.val.sheaf.map f eq w) := by
  obtain ⟨u,v,z,b,ht,d,c,rfl⟩ := g
  refine ⟨_,_,_,b.map f eq,?_,d.map f,?_,?_⟩
  · rw [ht]
    exact map_mul (core.map R.p f).hom u v
  · rw [QC.Line.Frame.vec_map]
    change _ = core.proj R.p _ (m.dye ((core.map R.p f).hom t)
      ((core.map R.p f).hom u) ((core.map R.p f).hom v))
    erw [m.dye_map (core.map R.p f).hom.toRingHom]
    refine (e.e.hom.naturality f eq b.vec).trans ?_
    change f (e.e.hom.app s b.vec) = _
    rw [c]
    exact congrArg (fun a => a.hom (m.dye t u v)) (core.map_proj R.p f).symm
  · rw [QC.Line.Frame.vec_map,QC.map_smul']

lemma dab (g : Lustre h m e p t q x y w)
    (zero : core.proj R.p A (q (m.panel h)) = 0) :
    Function.Bijective (fun a : A => a • w) ∧
      (e.e.hom.app s w : A) =
        core.proj R.p A (residue (zero_lt_one.trans_le p)
          (m.bead (r.square h x y) (S.tags l q (r.left h)) (S.tags l q (r.right h)))) := by
  obtain ⟨u,v,z,b,_,d,c,rfl⟩ := g
  obtain ⟨j,i⟩ := d.special zero
  constructor
  · let b' := b.scale i.unit
    have ew : b'.vec = z • b.vec := b.vec_scale _
    rw [← ew]
    have left : Function.LeftInverse b'.coeff (fun a => a • b'.vec) := by
      intro a
      change b'.coeff (a • b'.vec) = a
      erw [QC.Line.Frame.coeff_smul,QC.Line.Frame.coeff_vec,mul_one]
    exact ⟨left.injective, fun v => ⟨_,b'.coeff_smul_vec v⟩⟩
  · erw [j,e.e.hom.app_smul s z b.vec,c]
    exact mul_comm ..

lemma compat [PerfectRing A R.p] (le : (1:ℕ∞)+R.n ≤ l)
    {w' : e.L.val.sheaf.obj s'} {a} (edge : G.Edge a s s')
    (g : Lustre h m e p t q x y w)
    (g' : Lustre h m e p t q x' y' w')
    (hp : r.Pitched h q t) {q'} (eq : r.Matches q q')
    {u : S.Actor l A} {v : r.dst.Actor l A}
    (hu : u.Fits q) (hv : v.Fits q') (riv : r.Rivets u v)
    (ex : hu.act x = x') (ey : hv.act y = y')
    (f : A ⟶ B) (zero : f (core.proj R.p A (q (m.panel h))) = 0) :
    let tc := oldTone h m (Actor.lower p u)
    let tc' := newTone h m (Actor.lower p v)
    f (m.dst tc tc') • (e.L.val.sheaf.map f rfl (e.L.sheaf.act edge w)) =
      f (m.src tc tc') • (e.L.val.sheaf.map f rfl w') := by
  obtain ⟨i,j,z,b,_,d,c,rfl⟩ := g
  obtain ⟨i',j',z',b',k,d',c',rfl⟩ := g'
  let act := e.L.sheaf.act edge
  let π := core.proj R.p A
  have bij := ConcreteCategory.bijective_of_isIso π
  obtain ⟨ρ,eρ⟩ := bij.surjective (b'.coeff (act b.vec))
  have w : act b.vec = π ρ • b'.vec := by rw [eρ]; exact (b'.coeff_smul_vec _).symm

  have ratio : m.dye t i j = ρ * m.dye t i' j' := by
    have ea : e.e.hom.app s' (act b.vec) = e.e.hom.app s b.vec :=
      e.e.app_act edge b.vec
    erw [w,e.e.hom.app_smul,c',c] at ea
    exact bij.injective (ea.symm.trans (map_mul π.hom ..).symm)
  intro tc tc'
  have col : f (m.dst tc tc' * (π ρ * z)) = f (z' * m.src tc tc') :=
    d.compat d' hp k ratio le eq hu hv riv ex ey f zero
  erw [act.map_smul z b.vec,w,smul_smul,mul_comm z,QC.map_smul',QC.map_smul',
    smul_smul,smul_smul]
  congr 1
  exact (map_mul f.hom ..).symm.trans
    (col.trans ((map_mul f.hom ..).trans (mul_comm ..)))

end Lustre
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
