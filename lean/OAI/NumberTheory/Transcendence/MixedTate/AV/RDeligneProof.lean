module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.RDeligne
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

public section

namespace OAI.NumberTheory.Transcendence.Groups

theorem DeligneForOne.assemblyStep : DeligneForOne where
  filtrations h := ⟨h.W_eq, h.F_eq⟩
  comm h := h.comm
  action M := M.action_spec

end OAI.NumberTheory.Transcendence.Groups
