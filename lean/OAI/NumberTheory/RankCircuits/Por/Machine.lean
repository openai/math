/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Token

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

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

variable {X Y Z : z.main.H.Obj}

/-- Deck at reference tag, plus origin (scaled). -/
structure Machine (_S : Stage F ξ ε r) (X : z.main.H.Obj) where
  deck : Deck z r.p X
  flag : X.Flag
  fit : flag.Fits gS

variable {S}

namespace Machine

variable (M : S.Machine X)

def run : Token → X.Flag
  | .zero => M.flag
  | k => S.act M.deck k • M.flag

lemma run_eq (k) : M.run k = (S.act M.deck k).move M.flag := by
  cases k
  · exact (one_smul X.Aut M.flag).symm
  all_goals rfl

lemma run_cut (k t) :
    (M.run k).cut t = (S.act M.deck k).image (M.flag.cut t) := by rw [M.run_eq]; rfl

def body (v : S.board.Sized X) : Body S.board X where
  size := v
  run := M.run
  fit k := by rw [M.run_eq]; exact push_fits (Iso.surjective _) M.fit
  length k t := by rw [M.run_cut,Iso.dim_image]; rfl

def down {f : X ⟶ₕ Y} (epi : f.Surjective) (c : M.deck.Closed f.ker) : S.Machine Y :=
  ⟨M.deck.down epi c, epi.push M.flag, push_fits _ M.fit⟩

end Machine


structure Wire (M : S.Machine X) (N : S.Machine Y) (f : X ⟶ₕ Y) : Prop where
  epi : f.Surjective
  link : M.deck.Link N.deck f
  cut (t) : f.image (M.flag.cut t) ≡ₐ[gS] N.flag.cut t

namespace Wire

variable {M : S.Machine X} {N : S.Machine Y} {P : S.Machine Z}
  {f : X ⟶ₕ Y} {g : Y ⟶ₕ Z}

lemma comp (n : Wire N P g) (m : Wire M N f) : Wire M P (g.comp f) :=
  ⟨n.epi.comp m.epi,n.link.comp m.link,fun t => by
    rw [Hom.image_comp]; exact (ee_image _ (m.cut t)).trans (n.cut t)⟩

lemma cancel (m : Wire M N f) (w : Wire M P (g.comp f)) : Wire N P g :=
  ⟨fun _ z => let ⟨x,e⟩ := w.epi z; ⟨_,(g.comp_apply _ _).symm.trans e⟩,m.link.cancel m.epi w.link,
    fun t => (ee_image _ (m.cut t).symm).trans (by rw [← Hom.image_comp]; exact w.cut t)⟩

lemma down (M : S.Machine X) (epi : f.Surjective) (c : M.deck.Closed f.ker) :
    Wire M (M.down epi c) f :=
  ⟨epi,M.deck.link_down epi c,fun _ => .refl _⟩

lemma bridge (m : Wire M N f) {v u} : Bridge (M.body v) (N.body u) f := by
  refine ⟨m.epi, fun k t => ?_⟩
  dsimp only [Machine.body]
  rw [M.run_cut,N.run_cut,← Hom.image_comp,(S.across_act m.link k).eq,Hom.image_comp]
  exact ee_image _ (m.cut t)


/-- Negligible cost mismatch at sized destination. -/
lemma near (m : Wire M N f) (v : S.board.Sized Y) :
    N.flag.nd (m.epi.push M.flag) ≺ 1 := by
  trop [S.board.near v (by intro t; exact (m.cut t).symm) N.fit (push_fits m.epi M.fit)]

end Wire
