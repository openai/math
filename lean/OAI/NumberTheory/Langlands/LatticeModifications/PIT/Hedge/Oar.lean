module
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

open DG Filter Bench
variable {I D : Type} {M : Machine I} [AddCommGroup D]

namespace Hedge
variable (H : Hedge M)

structure Oar where
  clear : H.Open
  m (i) : (M.bench i).S.Move
  into : ∀ᶠ i in H.st.U.f, (M.bench i).S.act (m i) ⊤ ≤ H.region i

variable {H} {eff : D → Prop}
local notation "G" => H.grove.seeds eff

abbrev loaded (x : (G).Obj) (a : H.thread) : (G).Obj :=
  (H.attach x.1 a, x.2)

@[expose] def Open.load (h : H.Open) (x : (G).Obj) (a b : H.thread) (f : Thread.Arr a b)
    (hf : Thread.Supported H.region f) :
    (G).edge (loaded x a) (loaded x b) :=
  h.static eff (H.attach x.1 a) (H.attach x.1 b) rfl (fun i => (M.bench i).A.wl (x.1.1.aux i) (f i))
    (hf.mono fun _ p => p.wl _) _

namespace Oar
variable (k : H.Oar)

abbrev move {a b : H.thread} (f : Thread.Arr a b) : Thread.Arr a b :=
  fun i => (M.bench i).s.move (k.m i) (f i)

lemma secure {a b : H.thread} (f : Thread.Arr a b) :
    Thread.Supported H.region (k.move f) :=
  k.into.mono fun i p => (((M.bench i).s.supports_top _).move _).mono p

abbrev edge (x : (G).Obj) (a b : H.thread) (f : Thread.Arr a b) :=
  k.clear.load x a b (k.move f) (k.secure f)

lemma move_wire {a b : H.thread} (f : Mor a b) :
    k.move (Thread.wire f) = Thread.wire f :=
  funext fun i => (M.bench i).s.move_passive _ _

lemma edge_fixed (x : (G).Obj) (a b : H.thread) (f : Thread.Arr a b)
    (hf : Thread.Supported H.region f) (fixed : k.move f = f) :
    k.edge x a b f = k.clear.load x a b f hf := by
  have : ∀ f' : Thread.Arr a b, ∀ h', f' = f →
      k.clear.load x a b f' h' = k.clear.load x a b f hf := by
    rintro _ _ rfl
    rfl
  exact this _ _ fixed

lemma edge_wire (x : (G).Obj) {a b : H.thread} (f : Mor a b) :
    k.edge x a b (Thread.wire f) = (k.clear.carriage eff).push x f :=
  k.edge_fixed x a b _ (.of_forall fun _ => Stored.supports_passive ..) (k.move_wire f)

end Oar
end Hedge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
