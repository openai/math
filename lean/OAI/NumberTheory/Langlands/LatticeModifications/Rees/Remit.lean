module
import OAI.NumberTheory.Langlands.Probe.Skirt
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Vienna
public import OAI.NumberTheory.Langlands.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Mail
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Static

/-!
Transfer a Peak assessment to source using dominance and postage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak Lab Loop Transit DG _root_.CategoryTheory

lemma Dominated.fares {C D : TriCat.{0}} {P : Price C} {Q : Price D} {X Y}
    {s : Score} {K : Key} {inp : ℂ → Fare} {a b : ℝ} {z : ℂ} {t : ℝ}
    (l : Dominated P X Q Y) (ht : 0 < t)
    (r : s.Rates K inp a b z (t • Q.fare Y)) :
    s.Rates K inp a b z (t • P.fare X) := by
  have h : (t • P.fare X).Z = (t • Q.fare Y).Z := congrArg (t • ·) l.charge
  have k : (t • P.fare X).m ≤ (t • Q.fare Y).m :=
    mul_le_mul_of_nonneg_left l.mass ht.le
  refine ⟨h.trans r.Z, fun d v => ?_, ?_, ?_, fun d v => k.trans (r.mass d v)⟩
  · rw [h]
    exact r.charge d v
  · intro p f
    exact ((P.fare X).smul_ge p ht).mpr (fun q w => l.r_vanish
      (((Q.fare Y).smul_ge p ht).mp (r.ge p f) q w))
  · intro d v p f
    exact ((P.fare X).smul_low _ ht).mpr (fun q w => l.r_vanish
      (((Q.fare Y).smul_low _ ht).mp (r.low d v p f) q w))

variable {ι σ : Type} {S : Test ι} {L : Lab σ} {b : Branch S L}
  {H : σ → ℚ} {M N : Metal} {e : Rally (turf M) (turf N)}

namespace Transit


variable [BUP.Law]
    {X : (S.Rep M.C).Obj} {Y : (S.Rep N.C).Obj}

lemma Rails.ahead (r : Rails M e) (m : M.price.Complete) (p : b.Plumb H)
    (k : e.Keeps X Y) :
    Ahead b X Y := by
  have := r.sound.ne
  cases r with
  | mk L l _ _ f _ =>
    exact Ahead.through m l.complete (p.feasible L l.complete) f
      (fun A B h => k.dom A B h)

def onDisplay {b : Branch S L} {M : Metal} {f : S.Feasible M.C}
    (P : Price (b.face M f).C.triCat) :
    Assay S.T.bar M.C where
  D := (b.face M f).C
  read := (b.showRep M f).rep
  price := P

variable [MailLaw]

lemma Rails.post {z c} (r : Rails M e) (m : M.price.Complete) (n : N.price.Complete)
    (p : b.Plumb H) (t : b.Tied z c) (f g)
    (k : e.Keeps X Y) :
    Knot.Post c (b.spot z M f) ((b.showRep M f).obj X)
      (b.spot z N g) ((b.showRep N g).obj Y) := by
  cases r with
  | @mk I U _ L l K a F _ shows =>
    obtain ⟨w,⟨iso⟩,d⟩ := k
    let gN := t.good _ n g
    refine MailLaw.iso gN ((b.showRep _ g).h.mapIso iso) ?_
    let h := p.feasible L l.complete
    obtain ⟨D,o,u⟩ := t.display M L m l.complete F 1 shows f h
    refine MailLaw.bridge (t.good M m f) (t.good L l.complete h) gN o
      (t.joint (fun _ => L) (fun _ => l.complete) K a (fun _ => h) g w) ?_
    intro i P
    exact (Dominated.iso (u X).some).trans (d i (onDisplay (b := b) (M := L) (f := h) P))

end Transit

lemma Rally.Keeps.iso {K : DG.Shape} {src dst : Turf} {e : Rally src dst}
    {x : Diag K src.D} {y y' : Diag K dst.D}
    (k : e.Keeps x y) (i : y ≅ y') : e.Keeps x y' :=
  let ⟨w,a,b⟩ := k
  ⟨w, ⟨a.some ≪≫ i⟩, b⟩

namespace Transit

lemma Rails.assessed [BUP.Law] [MailLaw] (r : Rails M e)
    (m : M.price.Complete) (n : N.price.Complete) (p : b.Plumb H)
    {C : DGCat.{0}} [Stable C] {F : Enh C (S.Rep M.C)} {G : Enh C (S.Rep N.C)}
    {X : Diag seq C} {K inp s i a u k}
    (l : ∀ x, e.Keeps (F.ob x) (G.ob x))
    (pos : 0 < k)
    (ans : b.Assessed H N K inp s i a u k (G.comp X)) :
    b.Assessed H M K inp s i a u k (F.comp X) := by
  obtain ⟨_,t⟩ := p.tied
  intro f
  let g := p.feasible N n
  obtain ⟨Z,v,sZ,ans⟩ := ans g
  have h x := r.ahead m p (l x)
  obtain ⟨Y,w,sY,d⟩ := Ahead.apex (F := F) (G := G) (X := X) (f := f) (g := g) p h m n sZ
  have bill : b.bill M f (Y.ob 0) = b.bill N g (Z.ob 0) :=
    MailLaw.limit (t.good M m f) (t.good N n g) sY sZ
      (fun j => r.post m n p t f g (l (X.ob j)))
  exact ⟨Y,w,sY,
    fun z hz => (d z hz).fares (inv_pos.mpr pos) (ans.rates z hz),
    by rw [bill]; exact ans.panel⟩

end Transit


namespace Kiosk
open Peak PIT Supply Lab Wall Transit

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {w : Kiosk B}
  {H : Heart} {K : Type} {A : Mint H} {b : Bourse x y H K}
  {a : v.Bids} {P : High v} {R : Crown v} {N : Mint R.heart} {z : Stamp B}

variable {c : w.Facade p z a P R}
  {q : Award x y} {sat : ℚ} {inp : ℂ → Fare} {X : Diag seq (cpx w.Seed)}
  {G : Enh (cpx w.Seed) ((v.test a).Rep N.metal.C)}
  {e : Rally (turf A.metal) (turf N.metal)}
  [Test.PushLaw] [BUP.Law] [MailLaw]

theorem Couples.paid
    (k : Couples c A b N G e)
    (r : Rails _ e) (y₀ : A.Good 1) (n : N.Good 1)
    (hq : q.Ready p)
    (cash : Settles c.links q sat N.metal inp (G.comp X)) :
    w.Paid p.C A b q sat inp X := by
  obtain ⟨s,yes,U,V⟩ := cash
  refine ⟨s,yes,?_⟩
  intro h i l d _ j src ps u t z' one
  obtain ⟨D,run,leads⟩ := (k d j src ps).2
  let f := (c.atoll j).job i (l.f.obj t)
  have g : (branch q i).Plumb (active x y i).H := by
    cases i; exact hq.left; exact hq.right
  refine r.assessed y₀.metal.complete n.metal.complete g
    (G := (f.pre N.metal.C).enh.comp G) ?_
    (mul_pos hq.pos (pow_pos (by exact_mod_cast j.prop.1) _)) ?_
  · intro X
    obtain ⟨iso⟩ := run t
    exact (leads u X _).iso (iso.app X)
  · rw [DGCat.Obj.comp_assoc, ← Rat.cast_add]
    cases i
    · exact U _ _ _ _ (Duo.asked c.links.swap c.ready.slots.symm _ j.prop.1
        _ sat z' one.2 (d.yaw t) one.1)
    · exact V _ _ _ _ (Duo.asked c.links c.ready.slots _ j.prop.1
        _ sat z' one.2 (d.yaw t) one.1)

end Kiosk

theorem probeHighLaw [RoofLaw] : Kiosk.ProbeHighLaw := by
  intro σ _ d p h
  refine (Probe.spec ℚ d).resolves_curtain (Probe.resolvesOn d p ?_)
  obtain ⟨_,ha,h⟩ := h
  obtain ⟨a,g⟩ := Filter.mem_atTop_sets.mp ha
  exact ⟨a,fun x hx => h (g _ hx)⟩

theorem kioskLaw
    [RallyLaw] [RoofLaw] [Test.PushLaw]
    [PIT.Upper.Theorem] [CoinLaw]
    [BUP.Law] [PileLaw] [MailLaw] :
    KioskLaw where
  goal links u sib credit _ _ _ _ _ good valid := by
    have g := probeHighLaw
    let c : Kiosk.Facade _ _ _ _ _ _ := ⟨u,sib,credit,links⟩
    obtain ⟨N,_,G,n,r,o,k⟩ := Kiosk.couples g c good valid
    refine ⟨fun _ h _ _ => c.cover h, k.available g, ?_⟩
    intro q hq sat inp X cash
    exact k.paid r good n hq (cash N n G o)

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
