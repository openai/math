module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fond
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.TileReg
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeAdjust

/-!
# The nominal projection flies through any full completion of its input.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {o : r.Spark A} {B : Ordnance r.dst}
  {m n : ℕ}

def Roll.Flies {M : Model (Layer.plain S 1) A.T} (p : r.Roll A M B m n) : Prop :=
  ∀ ⦃F : R.Alg⦄ (u : p.U F) (x : S.atlas ⊤ F),
    (S.forget le_top).app x = (p.spool.map.app (p.src.app u)).2 →
    ∃ y : r.dst.atlas ⊤ F, (r.dst.forget le_top).app y = (p.arch.tgt.app u).2 ∧
      r.Joins (A.T.input.app (p.spool.flexBase.app (p.src.app u))) x y

theorem Beacon.flies [ChartedAPI R.k] (b : Beacon o)
    (ab : r.Match A B) (pos : 1 ≤ n) (le : n+3 ≤ m) :
    (b.roll ab pos le).Flies := by
  have l : 1 ≤ m := by omega
  let d := b.air l
  let c := d.coax
  have reed : c.Reeds := b.reeds l
  have good : d.Good o := b.good l
  intro F u x ex
  have br : r.Braced (A.T.input.app (c.t.app u)) := by
    obtain ⟨_,v,_,_,_,_,_,_,reg,f,hv,_⟩ :=
      reed.lift_duet (b.room l).toHall reed u u _ (GD.src_id ..) (GD.tgt_id ..)
    rw [← hv, c.t.naturality, A.T.input.naturality]
    exact (reed.spaced v reg).braced.map f

  have s : 0 < n := pos
  have e : n+1 ≤ m := by omega
  obtain ⟨y,j,ey⟩ := (good.inlet_joins u).adjust br (l := n) (by exact_mod_cast s)
    (by exact_mod_cast e) le_top (ex.trans (good.inlet_x u).symm)
  have low : (n:ℕ∞) ≤ m := by exact_mod_cast (show n ≤ m by omega)
  exact ⟨y,ey.trans (d.target low u).symm,j⟩

theorem Joins.house (ho : o.Valid) (ab : r.Match A B)
    {F K : R.Alg} [IsDomain F]
    (t : R.Coord F) (nz : core.proj R.p F t ≠ 0)
    (red : F ⟶ K) [IsLocalHom red.hom] (zero : R.line.map red t = (0 : R.Coord K))
    {x : S.atlas ⊤ F} {y y' : r.dst.atlas ⊤ F}
    (j : r.Joins (A.T.input.app t) x y) (j' : r.Joins (A.T.input.app t) x y') :
    ∃ w, r.Rivets 1 w ∧ Haul (B.T.input.app t) y y' w := by
  have sp := ho.spaced (ho.kindled_of_local t 0 red zero)
    (Exchange.reflect_reg (core.proj R.p F).hom.toRingHom (proj_injective_domain F)
      (isRegular_iff_ne_zero.mpr nz))
  rw [Trait.nudge_zero] at sp
  obtain ⟨w,fit,riv,act⟩ := exists_rivets (l := ⊤) (Actor.fits_one _) (ab.input t) sp
    le_top j j' (Actor.Fits.act_one ..)
  rw [Actor.lower_refl] at riv
  rw [forget_refl, forget_refl] at act
  exact ⟨w,riv,fit,act⟩

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
