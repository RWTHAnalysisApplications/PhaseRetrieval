# PhaseRetrieval

This is a library containing mathematical results for the problem of phase retrieval written in Lean and built on Mathlib.
The Code was partially generated using Codex, especially the proofs where solely implemented by Codex.

## Codex setup inside VS Code

Here we just want to give a very quick setup guide.

1. Install the Codex VS Code extension. The extension can be found [here](vscode:extension/openai.chatgpt)

2. Install the Lean4 skills from either [this](https://github.com/cameronfreer/lean4-skills/blob/main/INSTALLATION.md#openai-codex-cli) or [this](https://github.com/leanprover/skills) from the leanprover community. If you install the first option: *I followed the Tier 2 installation process for Codex, which consists of running a procided script that installs the GitHub repo and creates a symlink in `.agents/skills`. Next I added the variables via export to `.zshrc`. Then codex should detect `.agents/skills` and have those skills available.* If you install the second option: *Run `$skill-installer install https://github.com/leanprover/skills/tree/main/skills/*` in the Codex Session. Then codex stores those skills at `.codex/skills`.*

3. Install [Lean MCP](https://github.com/oOo0oOo/lean-lsp-mcp) (*I partially followed the setup guide, namely installing uv and ripgrep, although I installed both using homebrew. I added the MCP server using the Codex Extensions Settings UI using the command `uvx` and the arg `lean-lsp-mcp` and gave it the name `lean-lsp`. A quick sanity check with `/mcp` in the Codex chat should show the MCP server after a reload.*)

## Claude Code setup in VS Code

1. Install the Claude Code VS Code extension. The extension can be found [here](vscode:extension/Anthropic.claude-code).

2. Install the Lean4 skills from either [this](https://github.com/cameronfreer/lean4-skills/blob/main/INSTALLATION.md) or [this](https://github.com/leanprover/skills) from the leanprover community. For both you can type `/plugin` into the Claude Code Chat in VS Code and then seletced `Manage plugins` and then add each Marketplace and then install the skills from that Marketplace.

3. Install [Lean MCP](https://github.com/oOo0oOo/lean-lsp-mcp) (*Same as step 3 for the Codex setup. The server can be installed by typing `/mcp` in Claude Code Chat and then selecting `MCP servers` and adding a server following the same input as for the Codex case.*)

The files `STYLE.md` and `AGENTS.md` tell Codex what to do.
These files (only small adjustements were made) and workflow are borrowed from the BanLat library on GitHub.
A helpful introduction to the whole setup is given [here](https://davidmunozlahoz.github.io/aymath/The-LLM/#the-llm).
The Banach Lattice preliminaries for the Phase Retrieval results come from the BanLat library.