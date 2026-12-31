module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Agreement
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Slide

/-!
# Paying copies whose orders add

At any painted vigil, we can choose ready copies for all bounded
fees. Moreover *these* pages deliver section cuts that multiply:
at concatenation of payable badge words, products lie in
the paid cut at the sum fee modulo negligible length (through zoom;
gear cash units). And the claim can be used recursively: there is an
auxiliary `Earns`, closed under products and scalar tightenings on
actual sequences of cuts before comparing modulo negligible cost.

See `Orders` (year at height bound h), `Multiplies` (AE years,
for any fixed h). In particular `Orders.product` right below.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

namespace Vigil

open CategoryTheory.Langlands

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {K₀ : Costumer K} {sc : Script} {P : Plate l K₀ sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
variable (v : Vigil x U y)

/-- Pairing on actual section wires. Concatenation target word Z. -/
def prod (Z : Badges) {A B : Badges} (E : v.Notes A) (F' : v.Notes B) :
    v.Notes Z :=
  fun j => (v.gear j).c.map ((v.a.b j).mul A B Z)
    ((v.gear j).g.rect (E j) (F' j))

/-- Tighten with a depth scalar. -/
def tighten (t : ℝ) {A : Badges} (E : v.Notes A) : v.Notes A :=
  fun j => (tau t _).push (E j)

/-- More robust than comparing through overall length. -/
abbrev Earns (i : I) {A : Badges} (a : v.Fee) (E : v.Notes A) :=
  (v.reg i A).Pays a E

abbrev high (d : v.Fee → v.Copy) (i : I) (A : Badges) (a : v.Fee) :=
  v.issue A (d a (v.year i) A)

def Gap (i : I) (A : Badges) (E F' : v.Notes A) : Prop :=
  Tendsto (fun j =>
    gap (E j) (F' j) / (((v.k j).stamp A).factor * v.dA A j))
    (v.year i).f (nhds 0)

structure Orders (d : v.Fee → v.Copy) (h : ℝ) (i : I) : Prop where
  page {A a} : v.ok i A → v.Bounded h a →
    v.Page (v.year i) A h a (d a (v.year i) A)
  high {A a} : v.ok i A → v.Bounded h a → v.Earns i a (v.high d i A a)
  tighten {A a c} {t : ℝ} {E : v.Notes A} :
    v.ok i A → v.Bounded h a → v.Bounded h c →
      0 ≤ t → c ≤ Pillar.addC a t → v.Earns i a E → v.Earns i c (v.tighten t E)
  multiply {A B Z a b c} {E : v.Notes A} {F' : v.Notes B} :
    v.ok i A → v.ok i B → v.ok i Z → CatWords A B Z →
      v.Bounded h a → v.Bounded h b → v.Bounded h c → c ≤ a + b →
      v.Earns i a E → v.Earns i b F' → v.Earns i c (v.prod Z E F')
  gap {A a} {E : v.Notes A} : v.ok i A → v.Bounded h a → v.Earns i a E →
    v.Gap i A E (v.high d i A a)

/-- Orders add through these copies. -/
def Multiplies (d : v.Fee → v.Copy) : Prop :=
  ∀ h, ∀ᶠ i in U.f, v.Orders d h i

variable {v} {d : v.Fee → v.Copy} {h : ℝ} {i : I} {A B Z : Badges} {a b c : v.Fee}

theorem Orders.product (o : v.Orders d h i)
    (ha : v.ok i A) (hb : v.ok i B) (hz : v.ok i Z) (cat : CatWords A B Z)
    (ra : v.Bounded h a) (rb : v.Bounded h b) (rz : v.Bounded h (a+b)) :
    v.Gap i Z (v.prod Z (v.high d i A a) (v.high d i B b)) (v.high d i Z (a+b)) :=
  o.gap hz rz (o.multiply ha hb hz cat ra rb rz le_rfl (o.high ha ra) (o.high hb rb))

theorem Multiplies.ready (m : v.Multiplies d) (r : v.Bounded h a) :
    v.Ready h a (d a) :=
  (m h).mono fun _ o _ ok => o.page ok r

private def Suitable (v : Vigil x U y) (a : v.Fee) (V : UFrame I)
    (A : Badges) (B : v.Strip A) : Prop :=
  (v.wallet V A).Full a (v.issue A B) ∧ ∀ h, v.Bounded h a → v.Page V A h a B

private def supply (v : Vigil x U y) (a : v.Fee) : v.Copy :=
  fun V A => Classical.epsilon (Suitable v a V A)

private lemma receives (s : v.Safe i A h) (b : v.Bounded h a) :
    Suitable v a (v.year i) A (supply v a (v.year i) A) := by
  obtain ⟨_,f⟩ := s.fiscal
  obtain ⟨B,e,l,p,c⟩ := exists_full_dual (site := fun _ => v.G.loc)
    s.good f.special.healthy (s.room b) (s.full b)
  apply Classical.epsilon_spec
  exact ⟨B, f.full_post (s.room b) p, fun h z => ⟨e,l,c h z.2.2⟩⟩

private lemma earns_tighter (s : v.Safe i A h)
    (ra : v.Bounded h a) (rc : v.Bounded h c)
    {t : ℝ} (tp : 0 ≤ t) (le : c ≤ Pillar.addC a t)
    {E : v.Notes A} (e : v.Earns i a E) :
    v.Earns i c (v.tighten t E) := by
  obtain ⟨_,f⟩ := s.fiscal
  apply (f.pays_post (s.room rc) ((Epic.Crate.Pays.push e ra.2.1 tp).anti le)).mono
  filter_upwards [f.post_pre E] with j eq
  change (tau t _).push (E j) ≤ (v.ship j A).push ((tau (1*t) _).push _)
  change (v.ship j A).push _ = _ at eq
  erw [one_mul, ← Mor.seq_push, tau_nat, Mor.seq_push, eq]

variable [LocalCore C] [SemTensor C] [TailTensor C]

theorem Painted.orders (paint : v.Painted) : ∃ d, v.Multiplies d := by
  refine ⟨supply v, fun h => ?_⟩
  obtain ⟨_,trust⟩ := paint.good.trusted
  filter_upwards [paint.safe h, trust] with i safe tr
  exact {
    page := fun ok b => (receives (safe _ ok) b).2 h b
    high := fun ok b => (receives (safe _ ok) b).1.pay
    tighten := fun ok ra rc tp le e => earns_tighter (safe _ ok) ra rc tp le e
    multiply := by
      intro A B Z a b c E F' ha hb hz cat ra rb rc le ea eb
      obtain ⟨_,blend⟩ := tr.blend ha hb hz cat
      exact blend.pays (tr.promising ha).fiscal (tr.promising hb).fiscal
        (tr.promising hz).fiscal ra.2.1 rb.2.1 ((safe _ hz).room rc)
        (by rintro _ _ z ⟨rfl,rfl⟩; exact le _) ea eb
    gap := by
      intro A a E ha ra e
      apply Tendsto.congr _ ((tr.promising ha).fiscal.spans (receives (safe _ ha) ra).1 e)
      intro j
      change _ / (1 * _) = _
      rw [one_mul]
      rfl
  }

end Vigil
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
