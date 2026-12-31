module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Link

/-!
# Sector transfer on palette scans.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {D : Setting R}
  {a b : ℕ} {q r : Eon}
  (h : q.Valid S a) (h' : r.Valid S b)
  (i : R.I) {α β : Type}

/-- Badge-level correspondence for a palette map. -/
def Eon.Valid.Echoes
    (j : R.JAll) (c : β → Option α)
    (u : (h'.reed i β).Map (h.reed i α)) : Prop :=
  ∀ ⦃A : R.Alg⦄ [PerfectRing A R.p], IsField A →
    ∀ p (x : Badge S A), x.low r.l = (h'.reed i β).base.app p →
      h.Link h' i j c (u.f.app p) p x x

namespace Lamp

class GlowAPI (R : Roster) [ReelBase R] [Subsingleton R.I] : Prop where
  shines {S : Shape R} {D : Setting R} {a q} (h : Eon.Valid q S a)
    (i : R.I) {α : Type} [Finite α] {x : D.Dye α} :
    h.Clear x → h.Shines i x (h.light i x)
  named {S : Shape R} {a q} (h : Eon.Valid q S a)
    (i : R.I) (x : Badge S (baseAlg R.k)) z :
    x.low _ = (h.project i).app z → ∃ j : R.JAll, h.Named i (j • x) z
  band {S : Shape R} {a q} (h : Eon.Valid q S a)
    (i : R.I) {α : Type} (p : (h.reed i α).Y (baseAlg R.k)) :
    point p ⊥ ∈ h.band i α ↔ ∃ z c, palette.Picked p z c
  blank {S : Shape R} {D : Setting R} {a q} (h : Eon.Valid q S a)
    (i : R.I) {α : Type} [Finite α] {x y : D.Dye α} :
    h.Clear x → h.Clear y → x.mass ∉ R.band a → y.mass ∉ R.band a →
      h.light i x = h.light i y
  echo {S : Shape R} {D : Setting R} {a b q r}
    {h : Eon.Valid q S a} {h' : Eon.Valid r S b}
    {i : R.I} {α β : Type} [Finite α] [Finite β]
    {x : D.Dye α} {y : D.Dye β} {j : R.JAll} {c u} :
    h.Echoes h' i j c u → h.Clear x → h'.Clear y →
    y.Reads j (R.pitch (j i)) c x (R.keystone q.t) →
      u.Reads (h'.light i y) (h.light i x)
  transfer {S T : Shape R} {D : Setting R} {a b q r}
    {h : Eon.Valid q S a} {h' : Eon.Valid r T b}
    {i : R.I} {α β : Type} [Finite α] [Finite β]
    {x : D.Dye α} {y : D.Dye β} {j : R.JAll} {c m}
    {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    {d : D.Stone} {B : Badge S (CommAlgCat.of R.k K)}
    {B' : Badge T (CommAlgCat.of R.k K)}
    {p : (h.reed i α).Y (CommAlgCat.of R.k K)} :
    h.Clear x → h'.Clear y → y.Reads j m c x (R.keystone q.t) →
    h.Link h' i j c p ((h'.light i y).pick B'.inspector d) B B' →
    B.low _ = (h.reed i α).base.app p →
    (∀ k : R.JAll, ((j*k) • B').sector i ⊥ = (k • B).sector i ⊥ + m) →
      p = (h.light i x).pick B.inspector d
  down {S : Shape R} {a q r} (h : Eon.Valid q S a) (h' : Eon.Valid r S a)
    (e : q ≤ r) (i : R.I) (α : Type) [Finite α] :
    h.Echoes h' i 1 some (h.down h' e i α)

variable [ReelBase R] [Subsingleton R.I] [GlowAPI R]

lemma down_reads {q r} (h : Eon.Valid q S a) (h' : Eon.Valid r S a)
    (e : q ≤ r) (i : R.I) [Finite α] {x y : D.Dye α}
    (hx : h.Clear x) (hy : h'.Clear y)
    (g : y.Reads 1 0 some x (R.keystone q.t)) :
    (h.down h' e i α).Reads (h'.light i y) (h.light i x) :=
  GlowAPI.echo (GlowAPI.down ..) hx hy (by rw [Pi.one_apply, R.pitch_one]; exact g)

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
