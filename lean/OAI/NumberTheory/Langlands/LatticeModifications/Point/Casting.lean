module

public import OAI.NumberTheory.Langlands.LatticeModifications.Photograph

/-!
# Casting an issued Request

One heated or raw pricing setup; inside the mission, activated as a
camera on the stock with license and actual detector bank enclosure.
No compatibility needed on license through the lag.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Supply Rates EN _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]

structure Shot (S : FieldSetup F) (f : Face) {m : Micro} (w : Stock m) where
  R : Reel S.clock
  hire : Hire w R
  g : R.Groups
  net : g.Color → NetCmd S f R

variable {S : FieldSetup F} {f : Face} {m : Micro} {w : Stock m}
  (q : Shot S f w)

abbrev Shot.setup (s) (e : q.R.Levels) (B : Backdrop) (t : Tuner) :
    Setup B.rates t S.chassis s :=
  ⟨m,w,q.R,q.hire,e,q.g⟩

inductive Request (S : FieldSetup F) (f : Face) {m : Micro} (w : Stock m)
  | raw (q : Shot S f w)
  | heat (q : Shot S f w) (s : ℝ) (e : q.R.Levels)

variable {B : Backdrop} {W : WireSys B.N} {t : Tuner}

def Request.send (φ : Broadcast S B W f t) :
    Request S f w → B.Post W (w.lab B.rates S.chassis)
  | raw q => φ.raw q.hire q.g q.net
  | heat q s e => φ.heat (q.setup s e B t) q.net

def Request.Fits (B : Backdrop) (t : Tuner) (z : ℝ) : Request S f w → Prop
  | raw q => z ≤ m.M ∧ q.hire.RawFits q.g
  | heat q s e => z ≤ s ∧ (q.setup s e B t).Fits

variable [GenericKit.{0}] [VelocityKit.{0}]
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

abbrev Optic (o : Outpost B) (S : FieldSetup F) {m : Micro} (w : Stock m) :=
  Camera (o.rep.wire (w.lab B.rates S.chassis))

variable {T : Terrain l y}

def Shot.Hazy (c : T.Center f) (b : Band S.chassis q.R) (B' L : ℝ)
    (k : ∀ i, o.vox.cuts (b.bank B.rates q.g (some i))) :=
  ∀ i, (q.net i).Hot q.g i c L →
    Encloses o.vox m B' (b.energy o.choir m q.g (some i)) (k i)
      ((q.net i).net b o.choir q.g i c)

def Request.Acts (t : Tuner) (c : T.Center f) (a : Optic o S w) :
    Request S f w → Prop
  | raw q =>
    ∃ (M : q.hire.Layout B.rates t S.chassis q.g) (p : M.Prep o.vox) (k : M.Cuts o.vox),
      q.hire.License p ∧ a = ⟨_,M.mask p k⟩ ∧
      q.Hazy c (q.hire.raw t S.chassis) (rawCap m) m.coarse k
  | heat q s e =>
    ∃ u : (q.setup s e B t).Shutter o.vox, u.Works ∧ a = ⟨_,u.mask⟩ ∧
      q.Hazy c (q.setup s e B t).band (cap s) (body s) u.bankKer

variable {φ : Broadcast S B W f t} {x : Mission W o l y} {c : x.Seat f} {z : ℝ}

theorem Request.acts {r : Request S f w} (h : φ.Screen x c z) (e : r.Fits B t z) :
    ∃ a : x.I → Optic o S w,
      x.Receives (r.send φ) (fun j => (a j).cut) ∧
      ∀ᶠ j in x.U.f, r.Acts t (c j) (a j) := by
  cases r with
  | raw q =>
    obtain ⟨M,p,ok,u⟩ := h.raw e.1 e.2
    obtain ⟨k,v⟩ := u q.net
    exact ⟨fun j => ⟨_,M.mask p (k j)⟩,v.receives,
      v.encloses.mono (fun j hj => ⟨M,p,k j,ok,rfl,hj⟩)⟩
  | heat q s level =>
    obtain ⟨M,p,ok,u⟩ := h.heat e.1 e.2
    obtain ⟨k,v⟩ := u q.net
    exact ⟨fun j => ⟨_,M.mask p (k j)⟩,v.receives,
      v.encloses.mono (fun j hj => ⟨_,ok (k j),rfl,hj⟩)⟩

abbrev Gallery (S : FieldSetup F) (f : Face) {m : Micro} (w : Stock m) :=
  Finset (Request S f w)

abbrev Optic.image (a : Optic o S w) (d) (s : w.Songs S.chassis o.p) :=
  a.push d (w.ticket o.vox d s)

namespace Gallery

variable (g : Gallery S f w)

def send (φ : Broadcast S B W f t)
    {Y Z : Lab B.K} (e : Lab.Gate ((w.lab B.rates S.chassis).prod Y) Z) : B.Post W Z :=
  photo e (fun r : g => r.1.send φ)

/-- Coverage for each image follows by any individual budget test. -/
def Prudent (t : Tuner) (c : T.Center f) (a : Optic o S w) :=
  ∀ (d : ℝ) (s : w.Songs S.chassis o.p) (k : ℝ),
    (∀ r ∈ g, ∀ b : Optic o S w, r.Acts t c b → rk (Optic.image b d s) ≤ k) →
    rk (Optic.image a d s) ≤ g.card * k

def Shows (t : Tuner) (c : T.Center f) (a : Optic o S w) :=
  ∀ r ∈ g, ∃ b : Optic o S w, a.Shows b ∧ r.Acts t c b


lemma plays (h : φ.Screen x c z) (ok : ∀ r ∈ g, r.Fits B t z)
    {Y Z : Lab B.K} (e : Lab.Gate ((w.lab B.rates S.chassis).prod Y) Z) :
    ∃ a : x.I → Optic o S w,
      x.Receives (g.send φ e) (fun j => ((a j).addOn (o.rep.solder e)).cut) ∧
      ∀ᶠ j in x.U.f, g.Prudent t (c j) (a j) ∧ g.Shows t (c j) (a j) := by
  choose b hb hb' using fun r : g => Request.acts h (ok r r.2)
  refine ⟨_, h.valid.photo e (fun j r => b r j) hb,
    (eventually_all.mpr hb').mono (fun j hj => ⟨?_, ?_⟩)⟩
  · intro d s k he
    refine (Camera.loss_joint ..).trans ((Finset.sum_le_sum
      (fun (r : g) _ => he _ r.2 _ (hj r))).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  · exact fun r hr => ⟨_,Camera.plays _ ⟨r,hr⟩,hj ⟨r,hr⟩⟩

lemma Shows.mono {g g' : Gallery S f w} (sub : g' ⊆ g)
    {c' : T.Center f} {a : Optic o S w} (h : g.Shows t c' a) : g'.Shows t c' a :=
  fun r hr => h r (sub hr)
