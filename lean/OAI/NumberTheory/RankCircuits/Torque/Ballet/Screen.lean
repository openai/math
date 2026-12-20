/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Label

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


open Velo

namespace Fit
variable (hp : Fit p z K)

def stage (j : ℕ) : Focus (V ×ₕ V).unitView :=
  ⟨(p.duet j (fun _ => p.y.base)).unitPt, hp.wide.pair.mass⟩

/-- Screen relation. Requires split representative, not that the
dynamics preserve splitting. -/
def Reads (j : ℕ) (a : ℝ) (f : Sticky.Label) (x : (hp.stage j).Tang) :=
  ∃ F, x.Seen (p.duet j F).unitPt ∧ ∀ i, hp.Labelled j a f i (F i)

variable {hp} {j : ℕ}

lemma reads_of {F : Bin → V.Flag} {a f}
    (h : ∀ i, hp.Labelled j a f i (F i)) :
    ∃ x, hp.Reads j a f x ∧ x.Seen (p.duet j F).unitPt :=
  let s := (hp.stage j).seen_proj (p.duet_ui j hp.wide (fun i => (h i).ui))
  ⟨_,⟨F,s,h⟩,s⟩

variable (hp)

lemma sees_strand (j k A) {a} (nn : 0 ≤ a) :
    ∃ x, hp.Reads j a (A.stripe k) x ∧ x.Seen (p.setting j k p.y A a).unitPt :=
  reads_of (hp.strand j k A nn)


/-- All screen properties. -/
def screen (j : ℕ) : Screen (hp.stage j).Tang where
  reads := hp.Reads j
  strand ha A k :=
    let ⟨_,r,_⟩ := hp.sees_strand j k A ha
    ⟨_,r⟩
  mono' := by
    rintro _ _ _ _ _ _ ⟨F,sx,x⟩ ⟨G,sy,y⟩ le
    rw [sx.le sy]
    have h : ((p.duet j F).ntail (p.duet j G) 0)^2 ≺ 1 := by
      rw [Play.duet,Play.duet,couple,couple,hp.wide.ntail_sq,
        move_ntail_sq,move_ntail_sq]
      have h i := (x i).order (y i) (le i)
      trop only [h .main,h .store]
    trop only [h]
  inf := by
    rintro _ _ _ _ _ ⟨F,sx,x⟩ ⟨G,sy,y⟩
    refine ⟨fun i => F i ⊓ G i, ?_, fun i => (x i).inf (y i)⟩
    rw [← Play.duet_inf,HX.Obj.Flag.unitPt_inf]
    exact sx.inf sy
  sup := by
    rintro _ _ _ _ _ ⟨F,sx,x⟩ ⟨G,sy,y⟩
    refine ⟨fun i => F i ⊔ G i, ?_, fun i => (x i).sup (y i)⟩
    rw [← Play.duet_sup,HX.Obj.Flag.unitPt_sup]
    exact sx.sup sy
  mid := by
    rintro _ _ _ _ _ ⟨F,sx,x⟩ ⟨G,sy,y⟩
    refine ⟨_, ?_, fun i => (x i).mid (y i)⟩
    rw [← Play.duet_seg,unit_seg]
    exact sx.seg sy _

  trace := by
    rintro _ _ _ _ _ _ _ _ _ _
      ⟨F,sx,x⟩ ⟨G,sy,y⟩ ⟨F',sx',x'⟩ ⟨G',sy',y'⟩ eq
    apply ((sx.diff sy).eq (sx'.diff sy')).mpr
    simp only [Play.duet_ntr _ _ _ hp.wide]
    have h i := (x i).trace (y i) (x' i) (y' i) eq
    trop only [h .main,h .store]
  control := by
    intro e ep
    obtain ⟨c,pos,acc⟩ := hp.accuracy (show 0 < √(e/2) by positivity)
    refine ⟨c,pos,?_⟩
    rintro _ _ _ _ _ ⟨F,sx,x⟩ ⟨G',sy,y⟩ le
    have span := p.duet_span j hp.wide fun i => acc (x i) (y i) (le i)
    refine lt_of_le_of_lt (Capped.back (a:=(√(e/2))^2) ?_ (sx.D sy))
      (by rw [Real.sq_sqrt (by positivity)]; linarith)
    rw [Capped,EmbedStd.pow]
    xtrop only [span]

end Fit
