/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Tube

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

variable (ha : r.Tag ε i a) (hb : r.Tag ε j b) (ij : i < j)
include ij

lemma beam {A} (ok : z.main.OkLocal A) :
    ∃ u : (z.main.Lens a b r.p).End,
      (z.main.lo a b r.p).comp ((S.root ha).deck.spin A) = u.comp (z.main.lo a b r.p) ∧
      (z.main.hi a b r.p).comp ((S.root hb).deck.spin A) = u.comp (z.main.hi a b r.p) := by
  have e : std i = -((std (j-i).toNat : ℕˢ) : ℤˢ) + std j := by standardize; omega
  obtain ⟨x,y⟩ := z.main.beam_comm (S.pairing ha hb ij)
    (ok.retag (std i)) (ok.retag (std j))
    ((test_still S.test).coherent _) ((test_still S.test).coherent _)
    (by intro v σ; rw [← z.main.retag_asHigh,← z.main.retag_add_tag,← e])
  exact ⟨_,x.symm,y.symm⟩

include hb in
lemma lo_closed : (S.root ha).deck.Closed (z.main.lo a b r.p).ker := by
  intro _ ok _ _ hx
  obtain ⟨u,x,_⟩ := S.beam ha hb ij ok
  obtain ⟨y,k,rfl⟩ := Hom.mem_image.mp hx
  rw [Hom.mem_ker,← Hom.comp_apply,x,Hom.comp_apply,Hom.mem_ker.mp k,u.apply_zero]


def lensM : S.Machine (z.main.Lens a b r.p) :=
  (S.root ha).down (z.main.lo_surj (S.pairing ha hb ij)) (S.lo_closed ha hb ij)

lemma lo_wire : Wire (S.root ha) (S.lensM ha hb ij) (z.main.lo a b r.p) :=
  .down ..

lemma hi_link : (S.root hb).deck.Link (S.lensM ha hb ij).deck (z.main.hi a b r.p) := by
  intro A ok
  obtain ⟨u,x,y⟩ := S.beam ha hb ij ok
  have l := S.lo_wire ha hb ij
  exact y.trans (by rw [Pas.right_epi l.epi (x.symm.trans (l.link ok))])

omit ij

/-- Effective height realized on lower bar by one node. -/
def thick (_S : Stage F ξ ε r) (b : Slot) := b.nu / r.panelMass

include hb in
lemma thick_size : Size (S.thick b) ε := by
  unfold thick
  trop [S.sector hb,S.mat]

include ha hb ij

lemma lens_area :
    (z.main.Lens a b r.p).dim = S.area (a.t*r.p.log) (S.thick b) := by
  rw [z.main.dim_Lens (S.pairing ha hb ij),area,rate,← Scale.res_mul (S.mod_size (S.thick_size hb))
      (by trop [S.e,S.xi,S.mat,r.log])]
  unfold thick
  congr 1
  field_simp [S.mat.1.ne']

lemma lens_size : S.board.Sized (z.main.Lens a b r.p) := by
  rw [Board.Sized,S.lens_area ha hb ij]
  exact S.area_size (S.width ha) (S.thick_size hb)


def lens : Body S.board (z.main.Lens a b r.p) :=
  (S.lensM ha hb ij).body (S.lens_size ha hb ij)

lemma lens_mass :
    (S.lens ha hb ij).mass = span ε (a.t*r.p.log) * span ε (S.thick b) := by
  apply (S.lens ha hb ij).mass_st.unique
  rw [S.lens_area ha hb ij]
  exact S.area_mass (S.width ha) (S.thick_size hb)

lemma lo (H : Size h ε) (f : r.tube z.main a h ⟶ₕ z.main.Lens a b r.p)
    (e : f.comp (r.into z.main a h) = z.main.lo a b r.p) :
    Bridge (S.bar ha H) (S.lens ha hb ij) f :=
  ((S.inlet ha h).cancel (by rw [e]; exact S.lo_wire ha hb ij)).bridge

/-- Depth sufficient to hit lens via bar. -/
def kill (_S : Stage F ξ ε r) (a b : Slot) := (b.t + a.t) * r.p.log/b.a

omit ij in
lemma kill_size : Size (S.kill a b) ε := ha.lens_depth hb S.zone

lemma killed :
    (r.full z.main a).rollIm (z.main.G.res (S.kill a b)) ≤ (z.main.lo a b r.p).ker :=
  z.main.le_lo_ker (S.pairing ha hb ij)

lemma fed :
    ∃ f, Bridge (S.bar ha (S.kill_size ha hb)) (S.lens ha hb ij) f := by
  refine ⟨(z.main.lo ..).barDesc (S.killed ha hb ij), S.lo _ _ _ _ _ ?_⟩
  ext; rw [Hom.comp_apply]; exact Hom.barDesc_toBar ..
